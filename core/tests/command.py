import ast
import contextlib
import functools
import io
import json
import os
import re
import select
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from unittest import mock
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import contract
import lines
import objects
import pel
import switches
import unneeded
import verify
from contract import Unsaid, functions

CORE = Path(__file__).resolve().parents[1]
ROOT = CORE.parent
BIN = ROOT / "target/release"
EXAMPLES = CORE / "examples"

SKIP = """#include <stddef.h>
#include <stdint.h>
size_t text_skip(const uint8_t *s, size_t n) {
    size_t i = 0;
    while (i < n && s[i] == ' ')
        i++;
    return i;
}
"""
END = SKIP.replace("text_skip", "text_end").replace("== ' '", "!= 0")
TEXT = """pub fn text_skip(s: &[u8]) -> usize
    ensures result <= s.len(), forall i in 0..result: s[i] == b' '
{
    let mut i = 0;
    while i < s.len() && s[i] == b' ' { i += 1; }
    return i;
}

pub fn text_end(s: &[u8]) -> usize
    ensures result <= s.len(), result < s.len() ==> s[result] == 0
{
    let mut i = 0;
    while i < s.len() && s[i] != 0 { i += 1; }
    return i;
}
"""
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


LANES = """pub fn copy6(o: &mut [u64; 6], from: &[u64; 6]) -> usize
    ensures forall i in 0..6: o[i] == from[i]
{
    for i in 0..6
        invariant forall j in 0..i: o[j] == from[j]
    {
        o[i] = from[i];
    }
    return 0;
}

pub fn far(o: &mut [u64; 4], from: &[u64; 4]) -> usize
    ensures forall i in 0..4: o[i] == from[i]
{
    for i in 0..4
        invariant forall j in 0..i: o[j] == from[j]
    {
        o[i] = from[i];
    }
    return 0;
}

pub fn shr4(o: &mut [u32; 4], a: &[u32; 4], b: &[u32; 4]) -> usize
    ensures forall i in 0..4: o[i] == (a[i] >> 3) ^ b[i]
{
    for i in 0..4
        invariant forall j in 0..i: o[j] == (a[j] >> 3) ^ b[j]
    {
        o[i] = (a[i] >> 3) ^ b[i];
    }
    return 0;
}

pub fn sub8(o: &mut [u16; 8], a: &[u16; 8], b: &[u16; 8]) -> usize
    ensures forall i in 0..8: o[i] == (a[i] + 65536 - b[i]) % 65536
{
    for i in 0..8
        invariant forall j in 0..i: o[j] == (a[j] + 65536 - b[j]) % 65536
    {
        o[i] = (a[i] + 65536 - b[i]) % 65536;
    }
    return 0;
}

pub fn not16(o: &mut [u8; 16], a: &[u8; 16]) -> usize
    ensures forall i in 0..16: o[i] == 255 - a[i]
{
    for i in 0..16
        invariant forall j in 0..i: o[j] == 255 - a[j]
    {
        o[i] = 255 - a[i];
    }
    return 0;
}

pub fn grow8(o: &mut [u16; 16], a: &[u8; 16]) -> usize
    ensures forall i in 0..16: o[i] == a[i]
{
    for i in 0..16
        invariant forall j in 0..i: o[j] == a[j]
    {
        o[i] = a[i];
    }
    return 0;
}

pub fn fill4(o: &mut [u32; 4], x: u32) -> usize
    ensures forall i in 0..4: o[i] == x
{
    for i in 0..4
        invariant forall j in 0..i: o[j] == x
    {
        o[i] = x;
    }
    return 0;
}

pub fn out1(o: &mut [u64; 2], a: &[u64; 2]) -> usize
    ensures o[0] == a[1] && o[1] == a[0]
{
    o[0] = a[1];
    o[1] = a[0];
    return 0;
}

pub fn indx(o: &mut [u64; 4], a: &[u64; 4]) -> usize
    ensures o[0] == a[2] && o[1] == a[3] && o[2] == a[0] && o[3] == a[1]
{
    o[0] = a[2];
    o[1] = a[3];
    o[2] = a[0];
    o[3] = a[1];
    return 0;
}

pub fn post6(o: &mut [u64; 6], from: &[u64; 6]) -> usize
    ensures forall j in 0..6: o[j] == from[j]
{
    let x0 = from[0];
    let x1 = from[1];
    let x2 = from[2];
    let x3 = from[3];
    let x4 = from[4];
    let x5 = from[5];
    o[0] = x0;
    o[1] = x1;
    o[2] = x2;
    o[3] = x3;
    o[4] = x4;
    o[5] = x5;
    return 0;
}

pub fn d3(o: &mut [u64; 3], from: &[u64; 3]) -> usize
    ensures forall j in 0..3: o[j] == from[j]
{
    let x0 = from[0];
    let x1 = from[1];
    let x2 = from[2];
    o[0] = x0;
    o[1] = x1;
    o[2] = x2;
    return 0;
}

pub fn big4(o: &mut [u32; 4]) -> usize
    ensures forall i in 0..4: o[i] == 65536
{
    for i in 0..4
        invariant forall j in 0..i: o[j] == 65536
    {
        o[i] = 65536;
    }
    return 0;
}

pub fn set8(o: &mut [u8; 8]) -> usize
    ensures forall i in 0..8: o[i] == 7
{
    for i in 0..8
        invariant forall j in 0..i: o[j] == 7
    {
        o[i] = 7;
    }
    return 0;
}

pub fn and8(o: &mut [u8; 8], a: &[u8; 8], b: &[u8; 8]) -> usize
    ensures forall i in 0..8: o[i] == a[i] & b[i]
{
    for i in 0..8
        invariant forall j in 0..i: o[j] == a[j] & b[j]
    {
        o[i] = a[i] & b[i];
    }
    return 0;
}

pub fn sum2(a: &[u64; 2]) -> usize
    ensures result == a[0].wrapping_add(a[1])
{
    return a[0].wrapping_add(a[1]);
}

pub fn neg1(o: &mut [u8; 16]) -> usize
    ensures forall i in 0..16: o[i] == 255
{
    for i in 0..16
        invariant forall j in 0..i: o[j] == 255
    {
        o[i] = 255;
    }
    return 0;
}
pub fn deal2(o: &mut [u8; 16], a: &[u8; 32]) -> usize
    ensures forall i in 0..16: o[i] == a[2 * i] ^ a[2 * i + 1]
{
    return 0;
}
pub fn deal4(o: &mut [u8; 8], a: &[u8; 32]) -> usize
    ensures forall i in 0..8: o[i] == a[4 * i] ^ a[4 * i + 2]
{
    return 0;
}
pub fn row4(o: &mut [u32; 4], a: &[u32; 16]) -> usize
    ensures forall i in 0..4: o[i] == (a[i] + a[12 + i]) % 4294967296
{
    return 0;
}
pub fn row2(o: &mut [u16; 8], a: &[u16; 8]) -> usize
    ensures forall i in 0..8: o[i] == a[i]
{
    return 0;
}
pub fn half(o: &mut [u8; 16], a: &[u16; 8], b: &[u16; 8]) -> usize
    ensures forall i in 0..8: o[i] == (a[i] + b[i] + 128) % 65536 / 256,
        forall i in 0..8: o[8 + i] == (a[i] + b[i] + 128) % 65536 / 256
{
    return 0;
}
pub fn wide(o: &mut [u16; 8], a: &[u8; 16], b: &[u8; 16]) -> usize
    ensures forall i in 0..8: o[i] == a[8 + i] * b[8 + i]
{
    return 0;
}
pub fn back(o: &mut [u8; 16], a: &[u8; 16]) -> usize
    ensures o[0] == a[0] & 248, forall i in 1..16: o[i] == a[i]
{
    return 0;
}
pub fn apart(o: &mut [u8; 16], a: &[u8; 16]) -> usize
    ensures forall i in 0..16: o[i] == a[i]
{
    return 0;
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
        if "--json" in args and done.stdout:
            return done.stdout.decode()
        return text

    def link_program(self, name):
        (self.work / "main.c").write_text("#include <stdlib.h>\nint main(void) { _Exit(0); }\n")
        flags = [] if sys.platform == "darwin" else ["-nostartfiles", "-Wl,-e,main"]
        subprocess.run(["cc", "-c", f"{name}.s", "-o", f"{name}.o"], cwd=self.work, check=True)
        subprocess.run(["cc", *flags, "main.c", f"{name}.o", "-o", "app"], cwd=self.work, check=True)

    def test_source_definition(self):
        code = """pub fn packets(items: usize, size: usize) -> usize
    requires items < 65536
    ensures result <= 65536
{
    if size == 0 || items == 0 { return 0; }
    let mut count = items / size;
    if items % size != 0 { count = count + 1; }
    return count;
}
"""
        file = self.work / "packets.pel"
        file.write_text(code)
        definition = self.pel("define", file, "packets")
        self.assertIn("path_result(items, size).ok", definition)
        self.assertIn("result <= 65536", definition)
        model = self.pel("define", file, "--executable")
        self.assertIn("fn path_result(", model)
        self.assertNotIn("spec fn", model)
        self.pel("build", "--library", file, "packets", "-o", "packets.o")
        self.pel(
            "check", file, "--definition", "--object", "packets.o",
            "--out", "checked", "--write-contract", "policy.peli",
        )
        self.assertEqual((self.work / "policy.peli").read_text(), definition)
        self.assertFalse((self.work / "checked/input.pel").exists())
        (self.work / "drive.c").write_text("""#include <stdint.h>
uint64_t packets(uint64_t, uint64_t);
int main(void) {
    for (uint64_t n = 0; n < 65536; ++n) {
        for (uint64_t k = 0; k < 37; ++k) {
            uint64_t answer = k ? n / k + (n % k != 0) : 0;
            if (packets(n, k) != answer) return 1;
        }
    }
    return 0;
}
""")
        subprocess.run(["cc", "-O2", "drive.c", "packets.o", "-o", "drive"], check=True, cwd=self.work)
        subprocess.run([self.work / "drive"], check=True, cwd=self.work, timeout=10)
        result = json.loads(self.pel(
            "verify", "checked", file, "packets", "--definition",
            "--object", "packets.o", "--program", "drive", "--json",
        ))
        self.assertTrue(result["accepted"])
        self.assertIsNone(result["receipt"]["Input"])
        self.assertEqual(result["program"]["sha256"], result["receipt"]["Linked"])
        self.assertEqual(result["program_status"], "open")
        self.pel("verify", "checked", "policy.peli", "--object", "packets.o")
        wrong = self.work / "damaged.bin"
        data = (self.work / "checked/body.bin").read_bytes()
        wrong.write_bytes(bytes([data[0] ^ 1]) + data[1:])
        self.pel("verify", "checked", file, "--definition", "--image", wrong, status=1)
        file.write_text(code.replace("count + 1", "count + 0"))
        refused = json.loads(self.pel("verify", "checked", file, "--definition", "--json", status=1))
        self.assertFalse(refused["accepted"])
        self.assertNotIn("receipt", refused)
        self.pel("check", file, "--definition", "--object", "packets.o", "--out", "stale", status=1)
        self.assertFalse((self.work / "stale").exists())

    def test_execution_selects_separate_functions_for_both_readers(self):
        file = self.work / "two.pel"
        file.write_text("fn one(x: usize) -> usize { return x; }\nfn two(x: usize) -> usize { return 2; }\n")
        args = (file, "one", "two", "--execution", "--json")
        group = json.loads(self.pel("check", *args, "--out", "proof"))
        self.assertEqual(group["scope"], "executions")
        self.assertEqual([r["symbol"] for r in group["definitions"]], ["one", "two"])
        for name in ("one", "two"):
            proofs = self.work / "proof" / "symbols" / name
            self.assertEqual({p.stem for p in proofs.glob("*.holproof")}, {"source", "candidate", "delivery"})
        result = json.loads(self.pel("verify", "proof", *args, "--python"))
        self.assertTrue(result["accepted"])
        self.assertTrue(all(item["receipt"]["Python"] for item in result["definitions"]))

    def test_execution_checks_the_entry_mask_and_enum_domain(self):
        source = """enum Signal { Closed, Ready, Busy }
fn signal(x: Signal) -> Signal { return x; }
"""
        file = self.work / "signal.pel"
        file.write_text(source)
        obj = self.work / "signal.o"
        self.pel("build", "--library", file, "signal", "-o", obj)
        args = (file, "signal", "--execution", "--object", obj, "--json")
        made = json.loads(self.pel("check", *args, "--out", "proof"))
        self.assertTrue(made["accepted"])
        replay = json.loads(self.pel("verify", "proof", *args, "--python"))
        self.assertTrue(replay["receipt"]["Python"])
        self.assertEqual(replay["receipt"]["Image"], made["receipt"]["Image"])
        original = obj.read_bytes()
        altered = bytearray(original)
        altered[made["object"]["at"] + 1] ^= 32
        obj.write_bytes(altered)
        self.pel("verify", "proof", *args, status=1)
        file.write_text(source.replace("Ready, Busy", "Ready"))
        self.pel("build", "--library", file, "signal", "-o", obj)
        self.assertEqual(obj.read_bytes(), original)
        self.pel("verify", "proof", *args, status=1)

    def test_execution_checks_unused_operations_even_after_an_assertion(self):
        file = self.work / "unused.pel"
        pure = "fn take(x: usize, d: usize) -> usize { return x; }\n"
        file.write_text(pure)
        flags = (file, "take", "--execution")
        self.pel("check", *flags, "--out", "proof")
        self.pel("build", "--library", file, "take", "-o", "plain.o")
        for prefix in ("", "assert 0 < d; "):
            file.write_text(pure.replace("return x;", prefix + "let lost = x / d; return x;"))
            self.pel("build", "--library", file, "take", "-o", "eager.o")
            self.assertEqual((self.work / "eager.o").read_bytes(), (self.work / "plain.o").read_bytes())
            self.pel("verify", "proof", *flags, "--object", "eager.o", status=1)
        file.write_text(pure)
        self.pel("verify", "proof", *flags, "--object", "plain.o")

    def test_execution_in_a_linked_loop(self):
        lib = self.work / "lib.pel"
        app = self.work / "app.pel"
        source = """fn count(s: &[u8]) -> usize {
    let mut n = 0;
    for i in 0..s.len() {
        n = n.wrapping_add(s[i]);
    }
    return n;
}
"""
        lib.write_text(source)
        app.write_text("use lib;\npub fn app(args: &[u8]) -> usize with io stack 1024 { return count(args); }\n")
        self.pel("build", "--library", lib, "count", "-o", "count.o")
        self.pel("build", app, "app", "--isolate", "count", "-o", "prog")
        flags = (lib, "count", "--execution", "--program", "prog", "--object", "count.o", "--json")
        chosen = json.loads(self.pel("check", *flags, "--out", "proof"))
        proof = self.work / "proof"
        self.assertTrue(chosen["accepted"])
        self.assertEqual(chosen["scope"], "execution")
        self.assertEqual(chosen["program_status"], "open")
        self.assertEqual(chosen["receipt"]["Linked"], verify.digest((self.work / "prog").read_bytes()))
        self.assertEqual(chosen["object"]["bytes"], chosen["program"]["bytes"])
        self.assertIn("inductive follow [rules]:", (proof / "reference.thy").read_text())
        for path in ("reference.thy", "demands.thy", "input.pel", "receipt.json"):
            (proof / path).unlink()
        checked = json.loads(self.pel("verify", proof, *flags, "--python"))
        self.assertTrue(checked["receipt"]["Python"])
        for field in ("reference", "demands", "selected", "program"):
            self.assertEqual(checked[field], chosen[field])
        lib.write_text(source.replace("wrapping_add(s[i])", "wrapping_add(i)"))
        self.pel("verify", proof, *flags, status=1)
        lib.write_text(source)
        obj = self.work / "count.o"
        damaged = bytearray(obj.read_bytes())
        damaged[chosen["object"]["at"]] ^= 1
        obj.write_bytes(damaged)
        self.pel("verify", proof, lib, "count", "--execution", "--object", obj, status=1)
        self.pel("check", *flags, "--out", "wrong", status=1)
        self.assertFalse((self.work / "wrong").exists())

    def test_execution_observes_memory_and_requires_a_body(self):
        source = """fn exchange(s: &mut [u8]) -> usize
    requires s.len() >= 2
{
    let x = s[0];
    s[0] = s[1];
    s[1] = x;
    return x;
}
"""
        file = self.work / "edit.pel"
        file.write_text(source)
        self.pel("check", file, "--execution", "--out", "bundle")
        self.pel("verify", "bundle", file, "--execution")
        self.pel("verify", "bundle", file, status=1)
        file.write_text(source.replace("s[1] = x;", "s[1] = 0;"))
        self.pel("verify", "bundle", file, "--execution", status=1)
        file.write_text(source.replace("s.len() >= 2", "s.len() >= 1"))
        self.pel("check", file, "--execution", "--out", "open", status=1)
        self.assertFalse((self.work / "open").exists())
        self.pel("check", file, "--execution", "--write-contract", "bad.peli", status=2)
        self.assertFalse((self.work / "bad.peli").exists())

    def test_definition_selects_one_local_name(self):
        file = "local.pel"
        (self.work / file).write_text("fn half(n: usize) -> usize { return n / 2; }\n")
        self.assertEqual(self.pel("define", file, "half"), self.pel("define", file))
        self.pel("define", file, "other", status=1)
        self.pel("check", file, "half", "--definition", "--out", "proof")
        self.pel("verify", "proof", file, "half", "--definition", "--python")
        self.pel("verify", "proof", file, "other", "--definition", status=1)

    def test_definition_of_a_guarded_decrement(self):
        file = self.work / "previous.pel"
        source = """pub fn previous(n: usize) -> usize {
    if n == 0 { return 640; }
    return n - 1;
}
"""
        file.write_text(source)
        args = (file, "previous", "--definition", "--object", "previous.o")
        self.pel("build", "--library", file, "previous", "-o", "previous.o")
        self.pel("check", *args, "--out", "proof")
        self.pel("verify", "proof", *args, "--python")
        file.write_text(source.replace("n - 1", "n - 2"))
        self.pel("build", "--library", file, "previous", "-o", "previous.o")
        self.pel("check", *args, "--out", "failed", status=1)
        self.assertFalse((self.work / "failed").exists())

    def test_definition_of_an_importing_module_function(self):
        file = self.work / "entries.pel"
        helper = self.work / "sizes.pel"
        helper.write_text("pub fn half(x: usize) -> usize { return x / 2; }\n")
        code = """use sizes;
fn pages(n: usize) -> usize { return half(n); }
fn unused(n: usize) -> usize { return 1; }
pub fn outside(n: usize) -> usize { return pages(n); }
"""
        file.write_text(code)
        expected = self.pel("define", file, "pages")
        self.assertNotIn("unused", expected)
        self.pel("build", "--library", file, "pages", "-o", "entry.o")
        self.assertIn("pages(", (self.work / "entry.h").read_text())
        args = ("pages", "--definition", "--object", "entry.o")
        self.pel("check", file, *args, "--out", "accepted")
        self.pel("verify", "accepted", file, *args, "--python")
        self.pel("build", "--library", file, "half", "-o", "missing.o", status=2)
        self.pel("define", file, "half", status=1)
        for alternate in [code.split("pub fn")[0], code.replace("fn pages(", "pub fn pages(")]:
            file.write_text(alternate)
            self.assertEqual(expected, self.pel("define", file, "pages"))
            self.pel("build", "--library", file, "pages", "-o", "alternative.o")
            self.assertEqual((self.work / "entry.o").read_bytes(), (self.work / "alternative.o").read_bytes())
            self.pel("verify", "accepted", file, *args)
        helper.write_text(helper.read_text().replace("/ 2", "/ 3"))
        self.pel("verify", "accepted", file, *args, status=1)

    def fractions(self):
        source = self.work / "app.pel"
        helper = self.work / "sizes.pel"
        helper.write_text(
            "fn half(n: usize) -> usize { return n / 2; }\n"
            "fn quarter(n: usize) -> usize { return n / 4; }\n"
        )
        source.write_text(
            "use sizes;\n"
            "pub fn app(args: &[u8]) -> usize with io stack 1024 {\n"
            "    return half(args.len()) + quarter(args.len());\n}\n"
        )
        self.pel("build", source, "app", "--isolate", "half", "--isolate", "quarter", "-o", "app")
        return source, helper, ("--entry", "app", "--definition", "--program", "app", "--json")

    def test_program_definitions(self):
        source, helper, flags = self.fractions()
        args = (source, "half", "quarter", *flags)
        checked = json.loads(self.pel("check", *args, "--out", "proof"))
        received = json.loads(self.pel("verify", "proof", *args, "--python"))
        for group in checked, received:
            self.assertTrue(group["accepted"])
            self.assertEqual(group["program_status"], "open")
            self.assertEqual([d["symbol"] for d in group["definitions"]], ["half", "quarter"])
            for item in group["definitions"]:
                self.assertEqual(item["receipt"]["Linked"], group["executable"])
                self.assertEqual(item["receipt"]["Symbol"], item["symbol"])
                self.assertTrue(item["receipt"]["OK"])
        self.pel("verify", "proof", source, "quarter", "half", *flags)
        self.pel("build", "--library", helper, "half", "-o", "half.o")
        one = (helper, "half", "--definition", "--object", "half.o", "--program", "app")
        self.pel("check", *one, "--out", "one")
        self.pel("verify", "one", *one)
        image = self.work / "app"
        data = bytearray(image.read_bytes())
        data[received["definitions"][0]["program"]["at"]] ^= 1
        image.write_bytes(data)
        self.pel("verify", "one", *one, status=1)
        for action in ("verify", "proof"), ("check",):
            result = json.loads(self.pel(*action, *args, status=1))
            self.assertFalse(result["accepted"])
            first, second = result["definitions"]
            self.assertIn("linked bytes differ", first["reason"])
            self.assertTrue(second["accepted"])
            self.assertNotEqual(second["receipt"]["Linked"], received["executable"])

    def test_program_definition_limits(self):
        source, helper, flags = self.fractions()
        group = (source, "half", "quarter", *flags)
        for args in (
            (source, "half", "half", *flags),
            (source, "half", "--entry", "app", "--definition"),
            (source, "half", "--entry", "app", "--program", "app"),
            (source, "half", "--entry", "missing", "--program", "app", "--definition"),
            (source, *flags),
            (*group, "--object", "half.o"),
            (*group, "--write-contract", "page.peli"),
            (*group, "--watch"),
        ):
            self.pel("check", *args, "--out", "failed", status=2 if "--definition" not in args else 1)
        missing = json.loads(self.pel("check", source, "half", "absent", *flags, "--out", "failed", status=1))
        self.assertTrue(missing["definitions"][0]["accepted"])
        self.assertFalse(missing["definitions"][1]["accepted"])
        helper.write_text(helper.read_text().replace("/ 2", "/ 8"))
        mismatch = json.loads(self.pel("check", *group, "--out", "failed", status=1))
        first, second = mismatch["definitions"]
        self.assertIn("linked bytes differ", first["reason"])
        self.assertTrue(second["accepted"])
        self.assertFalse((self.work / "failed").exists())
        self.assertFalse((self.work / "page.peli").exists())

    def test_program_definition_progress(self):
        def elapsed(word):
            with mock.patch.object(word.over, "wait", side_effect=[False, True]):
                word.run()

        def check(*unused):
            self.assertGreater(signal.getitimer(signal.ITIMER_REAL)[0], 0)
            print("{}")

        self.addCleanup(signal.signal, signal.SIGALRM, signal.getsignal(signal.SIGALRM))
        command = ["check", "app.pel", "half", "--definition", "--seconds", "45"]
        for flags in ([], ["--json"]):
            args = pel.parser().parse_args(command + flags)
            text = io.StringIO()
            with (
                mock.patch.object(pel.Word, "start", elapsed),
                mock.patch("definitions.run", check),
                contextlib.redirect_stdout(text),
                contextlib.redirect_stderr(text),
            ):
                pel.definition(args)
            if args.json:
                self.assertEqual(json.loads(text.getvalue()), {})
            else:
                self.assertIn("10 s so far, the limit is 45 s", text.getvalue())

    def test_program_definition_watch(self):
        source, helper, flags = self.fractions()
        args = [source, "half", "quarter", *flags, "--watch"]
        command = [sys.executable, "-IB", CORE / "pel.py", "check", *args]
        with subprocess.Popen(command, cwd=self.work, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as run:
            def answer(ok):
                self.assertTrue(select.select([run.stdout], [], [], 60)[0])
                group = json.loads(run.stdout.readline())
                self.assertEqual(group["accepted"], ok)
                return group["definitions"]

            try:
                first, second = answer(True)
                self.assertFalse(first["proof_reused"] or second["proof_reused"])
                original = helper.read_text()
                stamp = helper.stat()
                new = helper.with_suffix(".new")
                new.write_text(original.replace("/ 2", "/ 8"))
                os.utime(new, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
                new.replace(helper)
                stale, kept = answer(False)
                self.assertIn("linked bytes differ", stale["reason"])
                self.assertTrue(kept["proof_reused"])
                self.pel("build", source, "app", "--isolate", "half", "--isolate", "quarter", "-o", "edited")
                (self.work / "edited").replace(self.work / "app")
                fresh, moved = answer(True)
                self.assertFalse(fresh["proof_reused"])
                self.assertTrue(moved["proof_reused"])
                self.assertNotEqual(fresh["receipt"]["Image"], first["receipt"]["Image"])
                self.assertEqual(moved["receipt"]["Image"], second["receipt"]["Image"])
                self.assertNotEqual(moved["receipt"]["Linked"], second["receipt"]["Linked"])
            finally:
                run.terminate()
                run.communicate(timeout=10)

    def test_build_checks_installed_revisions(self):
        source, helper, _ = self.fractions()
        output = self.work / "app"
        original = helper.read_text()
        command = [sys.executable, "-IB", CORE / "pel.py", "build", source, "app", "-o", output,
                   "--isolate", "half", "--isolate", "quarter", "--watch", "--prove", "--json"]
        with subprocess.Popen(command, cwd=self.work, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, bufsize=0) as run:
            def answer(event, number):
                self.assertTrue(select.select([run.stdout], [], [], 60)[0])
                raw = run.stdout.readline()
                self.assertTrue(raw, run.poll())
                result = json.loads(raw)
                self.assertEqual((result["event"], result["revision"]), (event, number))
                self.assertEqual(result["program_status"], "open")
                if "executable" in result:
                    self.assertEqual(result["executable"], verify.digest(output.read_bytes()))
                return result

            def edit(text):
                staged = helper.with_suffix(".new")
                staged.write_text(text)
                stamp = helper.stat()
                os.utime(staged, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
                staged.replace(helper)

            def read(number, accepted):
                build = answer("build", number)
                self.assertTrue(build["built"], build)
                result = answer("definitions", number)
                self.assertEqual(result["accepted"], accepted, result)
                self.assertEqual(result["snapshot"], build["snapshot"])
                self.assertEqual(result["executable"], build["executable"])
                rows = result["definitions"]
                self.assertEqual([r["symbol"] for r in rows], ["half", "quarter"])
                for row in rows:
                    if row["accepted"]:
                        self.assertEqual(row["receipt"]["Linked"], result["executable"])
                        self.assertEqual(row["receipt"]["Symbol"], row["symbol"])
                    else:
                        self.assertNotIn("receipt", row)
                return build, rows

            try:
                first, rows = read(1, True)
                self.assertFalse(any(r["proof_reused"] for r in rows))
                saved = output.read_bytes()
                edit(original.replace("/ 2", "/ )"))
                failed = answer("build", 2)
                self.assertFalse(failed["built"])
                self.assertNotIn("executable", failed)
                self.assertEqual(output.read_bytes(), saved)
                edit(original.replace("/ 2", "/ 8"))
                next_build, (half, quarter) = read(3, True)
                self.assertNotEqual(first["snapshot"], next_build["snapshot"])
                self.assertNotEqual(first["executable"], next_build["executable"])
                self.assertFalse(half["proof_reused"])
                self.assertGreater(half["proof_work"]["Obligations"], 0)
                self.assertGreater(half["proof_work"]["ReusedSteps"], 0)
                self.assertTrue(quarter["proof_reused"])
                self.assertEqual(quarter["proof_work"], {})
                edit(original.replace("/ 2", "+ 1"))
                invalid, (half, quarter) = read(4, False)
                self.assertNotEqual(first["executable"], invalid["executable"])
                self.assertFalse(half["accepted"])
                self.assertTrue(quarter["proof_reused"])
                edit(original)
                final, _ = read(5, True)
                self.assertEqual(final["snapshot"], first["snapshot"])
                self.assertEqual(final["executable"], first["executable"])
            finally:
                run.terminate()
                _, err = run.communicate(timeout=10)
            self.assertNotIn(b"Traceback", err)

    def test_background_checks_require_watched_programs(self):
        source = self.work / "entry.pel"
        source.write_text("pub fn app(args: &[u8]) -> usize with io stack 64 { return 0; }\n")
        paired = ("--watch", "--prove", "--isolate", "f")
        for args in [
            ("--prove",), ("--watch", "--prove", "--library"), ("--watch", "--json"),
            ("--prove", "--isolate", "f"), ("--prove", "--locate", "f"),
            (*paired, "--isolate", "f"), (*paired, "--without", "vectors"),
            (*paired, "--json", "--facts"), (*paired, "--library")
        ]:
            self.pel("build", source, "app", *args, status=2)

    def test_background_checks_drop_superseded_work(self):
        import edits
        from threading import Event

        waiting = Event()
        resume = Event()
        done = Event()
        visits = []
        replies = []
        output = self.work / "app"
        current = [verify.Sources(b"first", ())]

        def prepare(target, session, body):
            visits.append(body)
            if body == b"first":
                waiting.set()
                if not resume.wait(10):
                    raise RuntimeError("test did not release the first attempt")

            def bind(program, data):
                return dict(accepted=True, image=program.read_bytes(), input=body)
            return bind

        def show(args, answer):
            replies.append(answer)
            done.set()

        def install(files):
            current[0] = files
            checks.begin(files)([])
            output.write_bytes(files.source)
            checks.finish("installed", files.source)

        def project(session, root, files, names):
            return [files.source]

        with (
            mock.patch.object(edits, "Session"),
            mock.patch.object(edits.definitions, "program_bodies", project),
            mock.patch.object(edits.definitions.Target, "prepare", prepare),
            mock.patch.object(edits.definitions, "show", show),
            contextlib.redirect_stdout(io.StringIO()),
            edits.Checks(BIN, "app", ["half"], output, lambda: current[0], True) as checks,
        ):
            try:
                install(current[0])
                self.assertTrue(waiting.wait(5))
                install(verify.Sources(b"middle", ()))
                latest = verify.Sources(b"last", ())
                install(latest)
                job = checks.latest
            finally:
                resume.set()
            self.assertTrue(done.wait(5))
            self.assertEqual(visits, [b"first", b"last"])
            self.assertEqual(replies[0]["revision"], 3)
            self.assertEqual(replies[0]["definitions"], [
                dict(accepted=True, image=b"last", input=b"last")
            ])
            current[0] = verify.Sources(latest.source, ((Path("helper"), b"changed"),))
            checks.report(job, accepted=True)
            current[0] = latest
            output.write_bytes(b"replaced")
            checks.report(job, accepted=True)
            self.assertEqual(len(replies), 1)

    def test_background_selection_belongs_to_one_request(self):
        import edits
        files = verify.Sources(b"pub fn app(a: usize) -> usize { return a; }", ())
        checks = edits.Checks(BIN, "app", ["half", "quarter"], self.work / "app", lambda: files, True)
        first = checks.begin(files)
        fresh = checks.begin(files)
        parts = [("half", b"one"), ("quarter", b"two")]
        with self.assertRaises(RuntimeError):
            first(parts)
        with self.assertRaises(RuntimeError):
            fresh(parts[::-1])
        self.assertIsNone(checks.latest.bodies)
        fresh(parts)
        self.assertEqual(checks.latest.bodies, (b"\0one", b"\0two"))
        with self.assertRaises(RuntimeError):
            fresh([])
        cancelled = checks.begin(files)
        checks.finish(None)
        with self.assertRaises(RuntimeError):
            cancelled(parts)

    def test_resident_translation_checks_the_complete_source_and_worker(self):
        import component
        import edits

        src = b"""fn half(n: usize) -> usize { return n / 2; }
fn middle(n: usize) -> usize { return half(n); }
fn outer(n: usize) -> usize { return middle(n); }
"""
        changed = src.replace(b"/ 2", b"/ 8")
        files = ("defined.pel", "definition.peli", "model.pel")
        with contextlib.ExitStack() as session:
            compiler = session.compiler = verify.Compiler(BIN / "pel-core", self.work)
            session.observe = mock.Mock()
            translator = edits.Translator(session)

            def expected(source):
                defined, interface, _ = compiler.render(files, "definition", source, verify.OUTPUT)
                image, = compiler.render(("body.bin",), "compile", source, verify.OUTPUT)
                return defined, interface, image

            first = expected(src)
            self.assertEqual(translator.read("outer", src), first)
            session.observe.assert_called_once_with(opening=True)
            with mock.patch.object(translator, "query", side_effect=AssertionError):
                self.assertEqual(translator.read("outer", src), first)
            self.assertIsNone(translator.read("outer", src.replace(b"/ 2", b"/ ")))
            second = expected(changed)
            self.assertNotEqual(first[2], second[2])
            self.assertEqual(translator.read("outer", changed), second)
            for _, interface, _ in (first, second):
                original = component.declared(interface)
                with mock.patch.object(contract, "ask", side_effect=AssertionError):
                    page = component.declared(interface, reader=translator.ask)
                    details = page.sure(reader=translator.ask)
                self.assertEqual((page.name, details), (original.name, original.row))
            compiler.env = verify.child(BIN)
            compiler.env["PEL_DISPATCH"] = "1" if compiler.env.get("PEL_DISPATCH") == "0" else "0"
            self.assertIsNone(translator.read("outer", changed))
            compiler.env = None
            compiler.budget = 0
            self.assertEqual(translator.read("outer", src), first)
            self.assertFalse(translator.saved)
            translator.worker.process.kill()
            translator.worker.process.wait(timeout=5)
            self.assertIsNone(translator.read("outer", changed))
            self.assertTrue(translator.worker.stopped)
            self.assertEqual(component.declared(second[1], reader=translator.ask).name, "outer")

    def test_definition_watch_discards_an_interrupted_snapshot(self):
        import definitions
        file = self.work / "sample.pel"
        old = "pub fn value() -> usize { return 1; }\n"
        new = old.replace("1", "2")
        file.write_text(old)
        args = pel.parser().parse_args(["check", str(file), "--definition", "--watch"])
        seen = []

        def pending(session, args, targets, inputs, *rest):
            current = inputs[0].source
            seen.append(current)
            if current == old.encode():
                file.write_text(new)
            return {"accepted": True, "source": current}

        with (
            mock.patch.object(definitions, "Session"),
            mock.patch.object(definitions, "group", pending),
            mock.patch.object(definitions, "show", side_effect=KeyboardInterrupt) as show,
        ):
            self.assertEqual(pel.definition(args), 0)
            self.assertEqual(seen, [old.encode(), new.encode()])
            show.assert_called_once_with(args, {"accepted": True, "source": new.encode()})
    def test_definition_examples_follow_the_selected_source(self):
        helper = self.work / "sizes.pel"
        helper.write_text("pub fn next(x: usize) -> usize {\n    return x + 1;\n}\n")
        source = self.work / "entries.pel"
        source.write_text("""use sizes;
fn pages(xs: &[u64], i: usize) -> usize
    requires i < xs.len()
    example xs.len() == 1, xs[0] == 7
{
    return next(xs[i]);
}
""")
        define = ("define", source, "pages")
        outside = self.pel(*define, "--example", "xs=[]", "i=0")
        self.assertIn("outside requires at line 3", outside)
        self.assertNotIn("undefined", outside)
        self.assertIn("defined, value 8", self.pel(*define, "--example"))
        fail = self.pel(*define, "--example", "xs=[18446744073709551615]", "i=0")
        self.assertIn("undefined at line 2 of sizes.pel", fail)
        self.assertIn("18446744073709551615 + 1", fail)
        helper.write_text(helper.read_text().replace("x + 1", "x + 2"))
        self.assertIn("defined, value 9", self.pel(*define, "--example"))
        self.pel(*define, "--sample", "257", status=1)
        self.pel(*define, "--sample", "1", "--executable", status=2)
        self.pel(*define, "--example", "xs=[]", status=1)

    def test_definition_samples_before_any_proof(self):
        source = self.work / "read.pel"
        source.write_text("pub fn read(xs: &[u8]) -> usize { return xs.read_u16_le(0); }\n")
        define = ("define", source)
        example = self.pel(*define, "--sample", "8")
        self.assertEqual(example, self.pel(*define, "--sample", "8"))
        self.assertIn("advisory definition example", example)
        self.assertIn("read xs=[]", example)
        self.assertIn("required 2 <= 0", example)
        self.assertIn("value 513", self.pel(*define, "--example", "xs=[1,2]"))
        self.assertEqual(list(self.work.iterdir()), [source])

    def test_definition_checks_the_complete_memory_change(self):
        file = self.work / "update.pel"
        original = """pub fn replace(data: &mut [u64], i: usize, next: usize) -> usize {
    if i >= data.len() { return 0; }
    let prior = data[i];
    data[i] = next;
    return prior;
}
"""
        file.write_text(original)
        self.pel("build", "--library", file, "replace", "-o", "update.o")
        args = ("--definition", "--object", "update.o")
        self.pel("check", file, "replace", *args, "--out", "received")
        self.pel("verify", "received", file, "replace", *args)
        file.write_text(original.replace("return prior;", "data[0] = next; return prior;"))
        self.pel("verify", "received", file, "replace", *args, status=1)

    def test_definition_limits(self):
        file = self.work / "word.pel"
        file.write_text("pub fn size(xs: &[u8]) -> usize { return xs.len(); }\n")
        self.assertIn("path_result(xs).ok", self.pel("define", file))
        self.pel("check", file, "--definition", "--out", "length")
        self.pel("verify", "length", file, "--definition")
        file.write_text("pub fn size(xs: &mut [u8]) -> usize { return xs.len(); }\n")
        self.assertIn("old(xs)", self.pel("define", file))
        self.pel("check", file, "--definition", "--out", "preserved")
        self.pel("verify", "preserved", file, "--definition")
        file.write_text("pub fn size(xs: &mut [i8]) -> usize { return xs.len(); }\n")
        self.pel("define", file, status=1)
        self.pel("check", file, "--definition", "--out", "unsupported", status=1)
        self.assertFalse((self.work / "unsupported").exists())
        file.write_text("pub fn plus(n: usize) -> usize { return n + 1; }\n")
        self.pel("check", file, "--definition", "--out", "unproved", status=1)
        self.assertFalse((self.work / "unproved").exists())
        self.pel("check", file, "--definition", "--types", status=1)
        self.pel("verify", "unproved", file, "--definition", "--watch", status=1)

    def test_pel_help(self):
        whole = self.pel("--help")
        for name in ("check", "build", "run", "verify", "goals", "define"):
            self.assertIn(name, whole)
            self.assertIn("pel " + name, self.pel(name, "--help"))

    def test_goals_locate_a_missing_fact_without_a_proof(self):
        source = self.work / "pick.pel"
        text = """pub fn pick(xs: &[u8], i: usize) -> usize
    requires i <= xs.len()
{
    return xs[i];
}
"""
        source.write_text(text)
        cache = self.work / "cache"
        with mock.patch.dict(os.environ, PEL_CACHE=str(cache)):
            args = ("goals", "pick.pel", "pick")
            result = json.loads(self.pel(*args, "--json", status=1))
            self.assertFalse(result["verified"])
            self.assertEqual(result["status"], "unproved")
            self.assertEqual(result["inputs"], {"pick.pel": verify.digest(source.read_bytes())})
            gap = result["goals"][0]
            self.assertEqual((gap["file"], gap["line"], gap["kind"]), ("pick.pel", 4, "access"))
            self.assertEqual(gap["need"], "i < xs.len()")
            self.assertIn("i <= xs.len()", gap["known"])
            told = self.pel(*args, status=1)
            self.assertIn("pick.pel:4", told)
            self.assertIn("i < xs.len()", told)
            self.assertIn("known", told)
            self.assertNotIn("checked_", told)
            self.assertIn("Proof pending", told)
            source.write_text(text.replace("i <=", "i <"))
            clear = json.loads(self.pel(*args, "--json"))
            self.assertEqual(clear["status"], "no_gaps_found")
            self.assertFalse(clear["verified"])
            self.assertEqual(clear["goals"], [])
            self.assertNotEqual(clear["inputs"], result["inputs"])
            self.assertFalse(cache.exists())
            self.pel(*args, "--out", "bundle", status=2)
            self.assertFalse((self.work / "bundle").exists())

    def test_goals_run_with_only_the_compiler(self):
        source = self.work / "limit.pel"
        source.write_text("pub fn limit(x: usize) -> usize ensures result < x { return x; }\n")
        tools = self.work / "tools"
        tools.mkdir()
        (tools / "pel-core").symlink_to(BIN / "pel-core")
        args = pel.parser().parse_args(["goals", str(source), "limit", "--json"])
        out = io.StringIO()
        with mock.patch.object(pel, "BIN", tools), contextlib.redirect_stdout(out):
            self.assertEqual(args.work(args), 1)
        report = json.loads(out.getvalue())
        self.assertFalse(report["verified"])
        self.assertEqual(report["goals"][0]["kind"], "postcondition")
        self.assertEqual(report["goals"][0]["line"], 1)

    def test_goals_name_the_guard_that_joins_at_an_invariant(self):
        source = self.work / "largest.pel"
        source.write_text("""pub fn largest(xs: &[u32]) -> usize
    requires 0 < xs.len()
    ensures result < xs.len(), forall j in 0..xs.len(): xs[j] <= xs[result]
{
    let mut best = 0;
    for i in 1..xs.len()
        invariant best < xs.len(), forall j in 0..i: xs[j] <= xs[best]
    {
        if xs[i] < xs[best] { best = i; }
    }
    return best;
}
""")
        report = json.loads(self.pel("goals", source, "largest", "--json", status=1))
        gap = report["goals"][0]
        self.assertEqual((gap["line"], gap["kind"]), (7, "invariant"))
        self.assertIn("xs[j] <= xs[best]", gap["need"])
        self.assertIn("check both branches of `xs[i] < xs[best]`", gap["hints"])

    def test_goals_separate_lemma_and_inline_calls(self):
        source = self.work / "sites.pel"
        source.write_text("""fn use_value(x: usize) -> usize { return x; }

inline fn adjust(y: usize) -> usize
    requires y < 5
{ return y; }

lemma bound(z: usize)
    requires z < 10
    ensures z < 12
{
}

pub fn caller(x: usize) -> usize
{
    bound(x);
    let y = adjust(x);
    return use_value(y);
}
""")
        result = json.loads(self.pel("goals", "sites.pel", "caller", "--json", status=1))
        lemma, inline = result["goals"]
        self.assertEqual((lemma["line"], lemma["need"]), (15, "x < 10"))
        self.assertNotIn("call", lemma)
        self.assertEqual((inline["line"], inline["need"]), (4, "x < 5"))
        self.assertEqual(inline["call"], {"file": "sites.pel", "line": 16})

    def test_goals_assume_a_helper_that_check_refuses(self):
        source = self.work / "assumed.pel"
        source.write_text("""fn called(x: usize) -> usize
    ensures result == x
{ return 0; }

pub fn caller(x: usize) -> usize
    ensures result == x
{ return called(x); }
""")
        caller = json.loads(self.pel("goals", "assumed.pel", "caller", "--json"))
        self.assertFalse(caller["verified"])
        self.assertEqual(caller["status"], "no_gaps_found")
        helper = self.pel("goals", "assumed.pel", "called", status=1)
        self.assertIn("unproved postcondition", helper)
        refused = self.pel("check", "assumed.pel", "caller", "--out", "proof", status=1)
        self.assertIn("not proved", refused)
        self.assertFalse((self.work / "proof").exists())

    def test_goals_watch_imported_conditions(self):
        source = self.work / "caller.pel"
        helper = self.work / "limit.pel"
        source.write_text("use limit;\npub fn run(x: usize) -> usize\n    requires x < 9\n{\n    return take(x);\n}\n")
        text = "fn take(x: usize) -> usize\n    requires x < 9\n{ return x; }\n"
        helper.write_text(text)
        command = [sys.executable, "-IB", CORE / "pel.py", "goals", "caller.pel", "run", "--watch", "--json"]
        with subprocess.Popen(command, cwd=self.work, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as run:
            def answer():
                self.assertTrue(select.select([run.stdout], [], [], 20)[0])
                return json.loads(run.stdout.readline())

            try:
                before = answer()
                self.assertEqual(before["status"], "no_gaps_found")
                stamp = helper.stat()
                edited = helper.with_suffix(".new")
                edited.write_text(text.replace("< 9", "< 8"))
                os.utime(edited, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
                edited.replace(helper)
                after = answer()
                self.assertEqual(after["status"], "unproved")
                self.assertNotEqual(before["inputs"]["limit.pel"], after["inputs"]["limit.pel"])
                gap = after["goals"][0]
                self.assertEqual((gap["file"], gap["line"]), ("limit.pel", 2))
                self.assertEqual(gap["call"], {"file": "caller.pel", "line": 5})
                self.assertEqual(gap["need"], "x < 8")
            finally:
                run.terminate()
                run.communicate(timeout=10)

    def test_goals_watch_matches_fresh_reports_after_recovery(self):
        source = self.work / "caller.pel"
        helper = self.work / "limit.pel"
        other = self.work / "other.pel"
        body = "use limit;\npub fn run(x: usize) -> usize requires x < 9 { return take(x); }\n"
        spec = "spec fn bound(x: usize) -> bool { x < 9 }\n"
        take = "fn take(x: usize) -> usize requires bound(x) == true { return x; }\n"
        source.write_text(body)
        helper.write_text(spec + take)
        other.write_text("fn take(x: usize) -> usize requires x < 4 { return x; }\n")
        args = ("goals", source.name, "run", "--json")
        command = [sys.executable, "-IB", CORE / "pel.py", *args, "--watch"]
        with subprocess.Popen(command, cwd=self.work, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as run:
            def compare(status):
                self.assertTrue(select.select([run.stdout], [], [], 20)[0])
                report = json.loads(run.stdout.readline())
                self.assertFalse(report["verified"])
                self.assertEqual(report, json.loads(self.pel(*args, status=status)))
                return report

            def edit(path, text):
                new = path.with_suffix(".new")
                new.write_text(text)
                new.replace(path)

            try:
                compare(0)
                edit(helper, spec.replace("< 9", "< 8") + take)
                compare(1)
                edit(source, body.replace("x", "item"))
                report = compare(1)
                self.assertIn("item", report["goals"][0]["need"])
                edit(helper, spec + take.replace("return x;", "return ;"))
                compare(2)
                edit(helper, spec + take)
                compare(0)
                edit(source, body.replace("use limit;", "use other;"))
                compare(1)
                edit(source, body.replace("use limit;", "").replace("take(x)", "x"))
                compare(0)
                edit(source, body)
                compare(0)
            finally:
                run.terminate()
                run.communicate(timeout=10)

    def test_goals_watch_preserves_the_step_limit_after_a_term_changes(self):
        source = self.work / "sorted.pel"
        original = (EXAMPLES / source.name).read_text()
        access = "to + 4 * i, d.read_u32_le(from + 4 * b)"
        altered = original.replace(access, access.replace("4 * i", "8 * i"), 1)
        self.assertNotEqual(original, altered)
        source.write_text(original)
        args = ("goals", source.name, "marks_sort", "--json", "--seconds", "30")
        command = [sys.executable, "-IB", CORE / "pel.py", *args, "--watch"]
        with subprocess.Popen(command, cwd=self.work, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as run:
            try:
                for text in (original, altered, original):
                    if text != source.read_text():
                        new = source.with_suffix(".new")
                        new.write_text(text)
                        new.replace(source)
                    self.assertTrue(select.select([run.stdout], [], [], 35)[0])
                    report = json.loads(run.stdout.readline())
                    self.assertFalse(report["verified"])
                    self.assertEqual(report, json.loads(self.pel(*args, status=1)))
            finally:
                run.terminate()
                run.communicate(timeout=10)

    def test_goals_report_a_budget_limit_as_pending(self):
        paths = {"": "caller.pel", "limit.pel": "lib/limit.pel"}
        table = "goals 3\n2 of limit.pel\tPostcondition\tpending\tresult <= x\n"
        table += "10\tPrecondition\tpending\tx < y\x1fx <= y\x1fopen\x1fhint: step limit\n"
        report = pel.goals.read_goals(paths, table)
        self.assertEqual(report["status"], "pending")
        self.assertEqual(report["total"], 3)
        call, helper = report["goals"]
        self.assertEqual((call["file"], call["line"], call["status"]), ("caller.pel", 10, "pending"))
        self.assertEqual(call["known"], ["x <= y"])
        self.assertEqual(call["hints"], ["step limit"])
        self.assertEqual(helper["file"], "lib/limit.pel")

    def test_goals_keep_timeouts_and_invalid_inputs_distinct(self):
        args = ("goals", EXAMPLES / "btree.pel", "btree_get", "--json")
        late = json.loads(self.pel(*args, "--seconds", "0.001", status=124))
        self.assertEqual(late["status"], "timed_out")
        self.assertFalse(late["verified"])
        self.assertIn("timed out", late["reason"])
        for invalid in ("-1", "nan", "inf"):
            self.pel(*args, "--seconds", invalid, status=2)
        missing = self.pel("goals", EXAMPLES / "find_from.pel", "absent", "--json", status=2)
        self.assertEqual(json.loads(missing)["status"], "unavailable")
        (self.work / "marked.pel").write_text("pub fn get(x: usize) -> usize {\n//= 100 elsewhere\nreturn x + 1;\n}\n")
        marked = self.pel("goals", "marked.pel", "get", "--json", status=2)
        self.assertIn("line markers", json.loads(marked)["reason"])

    def test_goals_discard_a_report_if_a_source_changed(self):
        source = self.work / "read.pel"
        source.write_text("pub fn read() -> usize { return 1; }\n")
        args = pel.parser().parse_args(["goals", str(source), "read", "--json"])

        def edit(*args):
            source.write_text("pub fn read() -> usize { return 2; }\n")
            return {"status": "no_gaps_found", "goals": [], "total": 1}

        out = io.StringIO()
        with mock.patch.object(pel.goals, "search", edit), contextlib.redirect_stdout(out):
            self.assertEqual(args.work(args), 2)
        report = json.loads(out.getvalue())
        self.assertEqual(report["status"], "unavailable")
        self.assertIn("inputs changed", report["reason"])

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

    def test_only_open_the_contract_of_a_possible_alias(self):
        source = self.work / "pair.pel"
        ordinary = "fn apart() -> usize { return 0; }\npub fn same() -> usize { return apart(); }\n"
        source.write_text(ordinary)
        args = pel.parser().parse_args(["check", str(source), "same"])
        with mock.patch("contract.ask", wraps=contract.ask) as ask:
            self.assertEqual(pel.wanted(args)[3], ["same"])
            ask.assert_called_once_with("names", ordinary)
            crossed = "pub fn copy(h: &mut [u32; 2], g: &[u32; 2]) -> usize\nsame\nor\napart h, g\n{ return 0; }\n"
            source.write_text(ordinary + crossed)
            with self.assertRaisesRegex(pel.Told, "same or apart"):
                pel.wanted(args)
            self.assertEqual([c.args[2] for c in ask.call_args_list if c.args[0] == "told"], ["copy"])

    def test_one_read_of_each_module_and_contract(self):
        source = self.work / "root.pel"
        middle = self.work / "middle.pel"
        common = self.work / "common.pel"
        page = self.work / "claim.peli"
        source.write_text("use middle;\nuse common;\npub fn read() -> usize { return two(); }\n")
        middle.write_text("use common;\nfn two() -> usize { return one() + one(); }\n")
        common.write_text("fn one() -> usize { return 1; }\n")
        page.write_text("pub fn read() -> usize ensures result == 2;\n")
        args = pel.parser().parse_args(["check", str(source), "--watch", "--contract", str(page)])
        with mock.patch.object(pel, "read", wraps=pel.read) as read:
            before = pel.contents(args)
            self.assertEqual([call.args[0] for call in read.call_args_list], [source, middle, common, page])
        inputs = [f.read_bytes() for f in (source, middle, common, page)]
        for path, old, new in ((common, "1", "3"), (page, "2", "6")):
            stamp = path.stat()
            path.write_text(path.read_text().replace(old, new))
            os.utime(path, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
            self.assertNotEqual(before, pel.contents(args))
        source.unlink()
        middle.unlink()
        common.unlink()
        page.unlink()
        body, known, used, names, client = pel.wanted(args, before)
        self.assertEqual(body, inputs[0])
        self.assertEqual(used, inputs[1:3])
        self.assertEqual(names, ["read"])
        self.assertEqual(known["read"].source[1], tuple(x.decode() for x in used))
        self.assertEqual(client.source, inputs[3])

    def test_focused_edits(self):
        main = self.work / "root.pel"
        left = self.work / "left.pel"
        right = self.work / "right.pel"
        body = b"pub fn run(x: usize) -> usize requires x < 10 ensures result == x + 2 { return value(x); }\n"
        first = b"const STEP: usize = 1;\nfn value(x: usize) -> usize requires x < 10 ensures result == x + STEP { return x + STEP; }\n"
        left.write_bytes(first)
        right.write_bytes(first.replace(b"= 1;", b"= 2;"))
        main.write_bytes(b"use left;\nuse right: value;\n" + body)
        args = pel.parser().parse_args(["check", str(main), "run", "--watch", "--focus"])
        with verify.Session(BIN, ROOT / "prover/theories") as session:
            def edited():
                files, _ = pel.contents(args)
                return session.choose(files.source, "run", files.imports(), focus=True)

            original = edited()
            _, worker = session.selector
            self.assertEqual(original, session.choose(main.read_bytes(), "run", [left.read_bytes(), right.read_bytes()]))
            self.assertTrue(session.check(original)["OK"])
            broken = main.read_bytes() + b"fn idle() -> usize { return ; }\n"
            with self.assertRaisesRegex(verify.Rejected, "expected a name"):
                session.choose(broken, "run", [left.read_bytes(), right.read_bytes()])
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                main.write_bytes(broken)
                selected = pel.wanted(args, pel.contents(args), session=session)
                self.assertFalse(pel.proofs(args, session, pel.Word(0, main), *selected))
            main.write_bytes(b"use left: value;\nuse right;\n" + body)
            with self.assertRaisesRegex(verify.Rejected, "postcondition"):
                session.check(edited())
            self.assertIs(worker, session.selector[1])
            main.write_bytes(b"use left;\nuse right: absent;\n" + body)
            with self.assertRaisesRegex(verify.Rejected, "absent"):
                edited()
            main.write_bytes(b"use left;\nuse right: value;\n" + body)
            self.assertEqual(edited(), original)
            stamp = right.stat()
            right.write_bytes(first.replace(b"= 1;", b"= 3;"))
            os.utime(right, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
            with self.assertRaisesRegex(verify.Rejected, "postcondition"):
                session.check(edited())
            self.assertIs(worker, session.selector[1])
            right.write_bytes(first + b"fn unfinished(")
            with self.assertRaisesRegex(verify.Rejected, "right.pel"):
                edited()
            right.write_bytes(first.replace(b"= 1;", b"= 2;"))
            self.assertEqual(edited(), original)
            self.assertIs(worker, session.selector[1])
            main.write_bytes(b"use right;\n" + body)
            self.assertEqual(edited(), session.choose(main.read_bytes(), "run", [right.read_bytes()]))
            self.assertIsNotNone(worker.process.poll())
            main.write_bytes(b"use left;\nuse right: value;\n" + body)
            self.assertEqual(edited(), original)
            _, stopped = session.selector
            stopped.process.terminate()
            stopped.process.wait(timeout=5)
            with self.assertRaisesRegex(verify.Rejected, "compiler stopped"):
                edited()
            self.assertEqual(edited(), original)
            _, clean = session.selector
            with mock.patch.dict(os.environ, {"PEL_BLOCKS": "0" if os.environ.get("PEL_BLOCKS") != "0" else "1"}):
                self.assertEqual(edited(), original)
                self.assertIsNotNone(clean.process.poll())
                self.assertEqual("PEL_BLOCKS=0" in session.line(), os.environ["PEL_BLOCKS"] == "0")
                _, last = session.selector
            with self.assertRaisesRegex(switches.Unknown, "compiler settings changed"):
                session.line()
        self.assertEqual(last.process.returncode, 0)
        for options in (["run"], ["--watch"], ["run", "--watch", "--lemmas"]):
            self.assertIn("--focus needs one name", self.pel("check", main, *options, "--focus", status=2))

    def test_focused_status_tracks_the_actual_tools(self):
        tools = self.work / "tools"
        tools.mkdir()
        for name in ("pel-core", "pel-prover", "pel-receive"):
            shutil.copy2(BIN / name, tools / name)
        label = tools / "built.txt"
        label.write_text(f"12345678 {switches.stamp(tools)}\n")
        src = b"pub fn read() -> usize { return 1; }"
        with verify.Session(tools, ROOT / "prover/theories", cache=None) as session:
            def selected():
                return session.choose(src, "read", focus=True)

            expected = session.choose(src, "read")
            self.assertEqual(selected(), expected)
            self.assertIn("compiler 12345678", session.line())
            label.write_text("87654321 stale\n")
            self.assertEqual(session.line(), switches.line(tools, "off"))
            with mock.patch.dict(os.environ, {"PEL_UNKNOWN": "1"}):
                with self.assertRaisesRegex(switches.Unknown, "unknown setting"):
                    selected()
            with mock.patch.dict(os.environ, {"PEL_STATS": "different"}):
                with self.assertRaisesRegex(switches.Unknown, "prover settings changed"):
                    selected()
            self.assertEqual(selected(), expected)
            for name in ("pel-core", "pel-prover", "pel-receive"):
                path = tools / name
                replacement = tools / "new"
                stamp = path.stat()
                shutil.copy2(path, replacement)
                with replacement.open("r+b") as binary:
                    binary.write(b"changed")
                os.utime(replacement, ns=(stamp.st_atime_ns, stamp.st_mtime_ns))
                replacement.replace(path)
                with self.assertRaisesRegex(switches.Unknown, f"{name} changed"):
                    session.line()
                with self.assertRaisesRegex(switches.Unknown, f"{name} changed"):
                    selected()
                shutil.copy2(BIN / name, replacement)
                replacement.replace(path)
                self.assertEqual(selected(), expected)

    def test_a_concurrent_contract_write_is_preserved(self):
        page = self.work / "claim.peli"
        pel.save_contract(page, b"first")
        pel.save_contract(page, b"first")
        with self.assertRaisesRegex(pel.Told, "exists and says something else"):
            pel.save_contract(page, b"second")
        self.assertEqual(page.read_bytes(), b"first")

    def test_type_watch_checks_standard_sources_before_showing_a_result(self):
        library = self.work / "lib"
        library.mkdir()
        helper = library / "numbers.pel"
        entry = self.work / "main.pel"
        entry.write_text("use numbers: size;\nfn main() -> error { return size(); }\n")
        helper.write_text("fn size() -> usize { return 1; }\n")
        command = [pel.application.compiler(), "watch", entry, library]
        read = pel.application.poll
        answers = []

        def edit_after_check(process):
            answer = read(process)
            answers.append(answer)
            if len(answers) == 1:
                helper.write_text("fn size() -> usize { return true; }\n")
            self.assertLess(len(answers), 6)
            return answer

        with (
            subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as compiler,
            mock.patch.object(pel.application, "poll", edit_after_check),
            mock.patch.object(pel.application.time, "sleep"),
        ):
            updates = pel.application.updates(compiler)
            self.assertIn(f"{helper}:1:", next(updates))
            self.assertIsInstance(answers[0], dict)
            helper.write_text("fn size() -> usize { return 2; }\n")
            self.assertEqual(next(updates), answers[0])

    def test_watch_withholds_an_answer_after_an_edit(self):
        source = self.work / "root.pel"
        helper = self.work / "one.pel"
        page = self.work / "claim.peli"
        source.write_text("use one;\npub fn read() -> usize { return first(); }\n")
        helper.write_text("fn first() -> usize { return 1; }\n")
        args = pel.parser().parse_args(["check", str(source), "--watch", "--write-contract", str(page)])
        outputs = io.StringIO()
        seen = []
        capture = pel.contents
        polls = 0

        def current(args):
            nonlocal polls
            if page.exists():
                raise KeyboardInterrupt
            polls += 1
            self.assertLess(polls, 12)
            return capture(args)

        def answer(args, session, word, body, known, used, names, client, *, save):
            seen.append(used[0])
            if len(seen) == 1:
                helper.write_text("fn first() -> usize { return 2; }\n")
                print("outdated")
                save(b"old")
            else:
                self.assertFalse(page.exists())
                print("latest")
                save(b"new")

        with (
            mock.patch.object(pel, "contents", current),
            mock.patch.object(pel, "proofs", answer),
            mock.patch.object(pel, "limited", return_value=contextlib.nullcontext()),
            mock.patch.object(pel.time, "sleep"),
            contextlib.redirect_stdout(outputs),
            contextlib.redirect_stderr(io.StringIO()),
            self.assertRaises(KeyboardInterrupt),
        ):
            pel.watch(args, None)
        self.assertEqual(len(seen), 2)
        self.assertNotEqual(*seen)
        self.assertNotIn("outdated", outputs.getvalue())
        self.assertIn("latest", outputs.getvalue())
        self.assertEqual(page.read_bytes(), b"new")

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
        for i, words in enumerate(("halves: proved,", "halves: not proved", "has no function or lemma 'halves'", "", "line 5: ", "halves: proved,", "halves: proved,")):
            self.assertIn(words, parts[i])
        self.assertNotIn("proved,", parts[3] + parts[4])
        self.pel("check", "pair.pel", "--watch", "--json", status=2)

    def long(self, *args):
        command = [sys.executable, "-IB", ROOT / "core/pel.py", "check", ROOT / "core/examples/get.pel", "json_get", *args]
        signal.signal(signal.SIGINT, signal.default_int_handler)
        signal.signal(signal.SIGHUP, signal.SIG_DFL)
        pipes = {"stdout": subprocess.PIPE, "stderr": subprocess.PIPE, "text": True}
        return subprocess.Popen(command, env=os.environ | {"PEL_CACHE": "0"}, **pipes)

    def test_a_long_check_says_so_and_ends(self):
        """A check says after ten seconds what it does, and a check that ran out of time judges nothing."""
        start = time.monotonic()
        out, said = self.long("--seconds", "15").communicate(timeout=120)
        self.assertGreater(time.monotonic() - start, 14)
        self.assertRegex(said, r"(?m)^(get\.pel|json_get): .*, 10 s so far, the limit is 15 s$")
        self.assertRegex(said, r"(?m)^pel: (get\.pel|json_get): not decided within 15 s, --seconds N gives it more$")
        self.assertNotIn("proved", out + said)

    def test_no_process_outlives_a_check(self):
        """The compiler and the provers end with the check, also when it is killed."""
        def family(root):
            rows = subprocess.run(["ps", "-axo", "pid=,ppid="], capture_output=True, text=True, check=True).stdout
            rows = [tuple(map(int, row.split())) for row in rows.splitlines()]
            found = {root}
            while more := {pid for pid, parent in rows if parent in found} - found:
                found |= more
            return found - {root}, {pid for pid, _ in rows}

        for sent in (signal.SIGINT, signal.SIGTERM, signal.SIGKILL):
            with self.subTest(sent=sent), self.long() as run:
                time.sleep(8)
                children, _ = family(run.pid)
                self.assertTrue(children)
                run.send_signal(sent)
                run.communicate(timeout=60)
                for _ in range(40):
                    left = children & family(run.pid)[1]
                    if not left:
                        break
                    time.sleep(0.25)
                self.assertEqual(left, set())

    def test_a_killed_run_leaves_no_folder_for_long(self):
        """A run removes its folder when it is told to end, and the folder of a run that was killed goes with the next."""
        place = self.work / "tmp"
        place.mkdir()
        (place / "pel-run-notours").mkdir()
        (place / "other").mkdir()
        (place / "pel-run-link").symlink_to(place / "other")
        foreign = {"pel-run-notours", "other", "pel-run-link"}

        def names():
            return {path.name for path in place.iterdir()} - foreign

        with mock.patch.dict(os.environ, {"TMPDIR": str(place)}):
            for sent in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP, signal.SIGKILL):
                with self.subTest(sent=sent), self.long() as run:
                    time.sleep(6)
                    self.assertEqual(len(names()), 1)
                    run.send_signal(sent)
                    run.communicate(timeout=60)
                    self.assertEqual(len(names()), int(sent == signal.SIGKILL))
            (self.work / "f.pel").write_text("pub fn f(a: usize) -> usize { return a; }\n")
            with self.long() as run:
                time.sleep(6)
                self.assertEqual(len(names()), 1)
                kept = names()
                self.pel("check", "f.pel")
                self.assertEqual(names(), kept)
                run.terminate()
                run.communicate(timeout=60)
            self.assertEqual({path.name for path in place.iterdir()}, foreign)

    def test_unknown_setting_stops_a_run(self):
        (self.work / "pair.pel").write_text(PAIR)
        with mock.patch.dict(os.environ, PEL_UNKNOWN="1"):
            for run in (("check", "pair.pel", "halves"), ("build", "--library", "pair.pel", "halves")):
                self.assertIn("unknown setting PEL_UNKNOWN", self.pel(*run, status=2))
            runners = ("verify.py", "program.py", "tests/verification.py", "tests/command.py", "tests/submission.py", "tests/parallel.py")
            for name in runners:
                more = ["pair.pel", "halves", "--out", "x"] if name == "program.py" else ["pair.pel"] if name == "verify.py" else []
                command = [sys.executable, "-IB", CORE / name, *more]
                done = subprocess.run(command, cwd=self.work, capture_output=True, text=True, timeout=60)
                with self.subTest(name=name):
                    self.assertNotEqual(done.returncode, 0)
                    self.assertIn("unknown setting PEL_UNKNOWN", done.stderr)

    def test_version_follows_the_built_tools(self):
        tools = self.work / "installed tools"
        tools.mkdir()
        self.assertIn("tools missing", switches.version(tools))
        for name in switches.BINARIES:
            (tools / name).write_bytes(name.encode())
        self.assertIn("metadata unavailable", switches.version(tools))
        source = self.work / "archive"
        source.mkdir()
        (source / "Cargo.toml").write_text('[workspace.package]\nversion = "1.2.3-dev"\n')
        (self.work / ".git").mkdir()
        with mock.patch.object(switches, "ROOT", source), mock.patch.dict(os.environ, PEL_COMMIT=""):
            with mock.patch.object(subprocess, "run", side_effect=AssertionError):
                switches.record_toolchain(tools)
        original = switches.version(tools)
        self.assertRegex(original, r"^pel 1\.2\.3-dev \(build [0-9a-f]{16}\)$")
        tools = tools.rename(self.work / "relocated")
        self.assertEqual(switches.version(tools), original)
        for name in switches.BINARIES:
            with self.subTest(name=name):
                (tools / name).write_bytes(b"different")
                self.assertIn("tools changed", switches.version(tools))
                (tools / name).write_bytes(name.encode())
        with mock.patch.dict(os.environ, PEL_COMMIT="12345678+"):
            switches.record_toolchain(tools)
        current = switches.version(tools)
        self.assertIn("commit 12345678+", current)
        self.assertIn(original.split("build ")[1][:16], current)
        manifest = tools / "toolchain.json"
        metadata = json.loads(manifest.read_bytes())
        for field, value in (("version", "\n"), ("tools", []), ("revision", None)):
            manifest.write_text(json.dumps(metadata | {field: value}))
            self.assertNotIn("build " + original.split("build ")[1][:16], switches.version(tools))
        manifest.write_text("{")
        self.assertIn("metadata unavailable", switches.version(tools))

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

    def test_scripts_alone_need_no_tool_settings(self):
        self.assertFalse((switches.SETTINGS - switches.PASSED) & switches.names(BIN))
        given = {"PEL_CACHE": "0", "PEL_MODEL": "1", "PEL_WORKERS": "2", "PATH": "/bin"}
        with mock.patch.dict(os.environ, given, clear=True), mock.patch.object(switches, "names") as names:
            self.assertEqual(switches.environment(BIN), {"PEL_WORKERS": "2", "PATH": "/bin"})
            names.assert_not_called()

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
        self.assertEqual(read - switches.SETTINGS - switches.names(BIN) - {"PEL_UNKNOWN", "PEL_EARLY", "PEL_PARENT"}, set())

    def test_permissions_follow_borrowed_fields(self):
        source = """struct Window { src: &[u8], dst: &mut [u8] }
struct Batch { data: Window, at: usize }
pub fn copy(w: Batch) -> usize
    requires w.at < w.data.src.len(), w.at < w.data.dst.len()
    changes w.data.dst[w.at]
    ensures result == w.data.src[w.at], w.data.dst[w.at] == result
{
    w.data.dst[w.at] = w.data.src[w.at];
    return w.data.dst[w.at];
}
"""
        file = self.work / "copy.pel"
        file.write_text(source)
        text = self.pel("check", "copy.pel", "copy", "--out", "bundle")
        self.assertIn("copy: proved", text)
        for extra in ((), ("--python",)):
            text = self.pel("verify", "bundle", "copy.pel", "copy", *extra)
            self.assertIn("w.data.dst overlaps no other slice", text)
            self.assertIn("reads only w.data.src and w.data.dst and writes only w.data.dst", text)
            self.assertIn("i != w.at ==> w.data.dst[i] == old(w.data.dst[i])", text)
        for change in (
            source.replace("src: &", "src: &mut "),
            source.replace("result == w.data.src[w.at]", "result == 0"),
            source.replace("changes w.data.dst[w.at]", "changes w.data.dst[0]"),
        ):
            file.write_text(change)
            self.assertIn("refused", self.pel("verify", "bundle", "copy.pel", "copy", status=1))
        file.write_text(source)
        body = self.work / "bundle/body.bin"
        raw = bytearray(body.read_bytes())
        raw[0] ^= 1
        body.write_bytes(raw)
        self.assertIn("refused", self.pel("verify", "bundle", "copy.pel", "copy", status=1))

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

    def test_a_borrowed_key_in_a_contract_file(self):
        page = self.work / "note.peli"
        file = self.work / "note.pel"
        file.write_bytes((EXAMPLES / "read_note.pel").read_bytes())
        self.pel("check", file, "--write-contract", page, "--out", "offer")
        text = page.read_text()
        self.assertIn("s[17..note_start(s)] == key", text)
        self.assertNotIn("note_fields", text)
        self.assertNotIn("struct Note", text)
        file.unlink()
        for extra in ((), ("--python",)):
            self.assertIn("accepted", self.pel("verify", "offer", page, *extra))
        page.write_text(text.replace("s[17..", "s[16.."))
        self.assertIn("refused", self.pel("verify", "offer", page, status=1))
        page.write_text(text.replace("== key", "!= key"))
        self.assertIn("refused", self.pel("verify", "offer", page, "--python", status=1))

    def test_concrete_contract_from_an_imported_helper(self):
        helper = self.work / "items.pel"
        caller = self.work / "read.pel"
        source = """spec fn first[T](s: &[T]) -> usize { s[0] }

fn get[T](s: &[T]) -> T
    requires s.len() > 0
    ensures result == first[T](s)
{
    return s[0];
}
"""
        text = """use items;

pub fn sum(a: &[u16], b: &[u32]) -> usize
    requires a.len() > 0, b.len() > 0
    ensures result == first[u16](a) + first[u32](b)
{
    let x = get[u16](a);
    let y = get[u32](b);
    return x + y;
}
"""
        helper.write_text(source)
        caller.write_text(text)
        self.pel("check", caller, "--write-contract", "sum.peli", "--out", "bundle")
        page = (self.work / "sum.peli").read_text()
        self.assertNotIn("[T]", page)
        self.assertIn("&[u16]", page)
        self.assertIn("&[u32]", page)
        image = (self.work / "bundle/body.bin").read_bytes()
        helper.write_text(source + "\nfn other[T](x: T) -> T { return x; }\n")
        self.pel("check", caller, "--contract", "sum.peli", "--out", "again")
        self.assertEqual(image, (self.work / "again/body.bin").read_bytes())
        helper.write_text(source.replace("return s[0];", "return 0;"))
        self.assertIn("cannot prove", self.pel("check", caller, status=1))
        helper.write_text(source)
        caller.write_text(text.replace("get[u16]", "get[u8]"))
        self.assertIn("another element type", self.pel("check", caller, status=1))
        caller.unlink()
        helper.unlink()
        for extra in ((), ("--python",)):
            self.assertIn("accepted", self.pel("verify", "bundle", "sum.peli", *extra))
        (self.work / "sum.peli").write_text(page.replace("s[0]", "0"))
        self.assertIn("refused", self.pel("verify", "bundle", "sum.peli", status=1))

    def test_pel_writes_the_contract(self):
        (self.work / "pair.pel").write_text(PAIR)
        self.assertIn("--write-contract takes one function", self.pel("check", "pair.pel", "--write-contract", "halves.peli", status=2))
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
        self.assertIn("write 'stack 0' in halves.peli", self.pel("verify", "foreign", "halves.peli", status=2))
        shutil.copytree(self.work / "foreign", self.work / "upset")
        for word, reason in ((0x911003FF, "moves the stack pointer"), (0xAA0003F2, "names the register x18")):
            (self.work / "upset/body.bin").write_bytes(word.to_bytes(4, "little"))
            text = self.pel("verify", "upset", "quiet.peli", status=1)
            self.assertIn(f"the word at byte 0 {reason}: a signal or the system can break such code", text)
        self.assertIn("takes a contract file", self.pel("verify", "foreign", "pair.pel", "halves", status=2))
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
        self.assertIn("says something else", self.pel("check", "pair.pel", "halves", "--write-contract", "halves.peli", status=2))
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
        self.assertIn("exists, remove it", self.pel(*build, status=2))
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
                self.assertIn(told, self.pel(*build, status=2))
                self.assertFalse((self.work / "total.proof").exists())

    def test_pel_check_refuses(self):
        wrong = PAIR.replace("result.0 == text.len() / 2", "result.0 == text.len()")
        (self.work / "pair.pel").write_text(wrong)
        text = self.pel("check", "pair.pel", status=1)
        self.assertIn("halves: not proved", text)
        self.assertIn("plain: proved", text)
        self.assertNotIn("/tmp", text)
        self.assertNotIn("checked_", text)
        self.assertIn("no function or lemma 'other'", self.pel("check", "pair.pel", "other", status=2))
        self.assertIn("pel build --library pair.pel halves | plain", self.pel("build", "--library", "pair.pel", status=2))
        self.pel("check", "missing.pel", status=2)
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

    def test_a_result_without_words_is_told(self):
        told = "the result: it may be any value, also data that the function has read"
        head = "pub fn wipe(s: &mut [u8]) -> usize"
        zeros = "forall i in 0..s.len(): s[i] == 0"
        for ensures, open_ in (("", True), (f" ensures {zeros}", True), (f" ensures {zeros}, result == 0", False)):
            with self.subTest(ensures=ensures):
                contract = functions(head + ensures + "\n{ return 0; }\n")["wipe"]
                self.assertEqual(told in contract.told(), open_)
                self.assertEqual(f" * For the caller: {told}.\n" in contract.header(), open_)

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
        used = functions("use parts;\n" + head + "\n{ return part(out, s, x); }\n", part)["whole"]
        self.assertIn(anything, used.told())

    def test_facts_keep_imported_source_locations(self):
        facts = "12 of helpers.pel\tloop\tlater\n8\tload\tlocal\n2 of helpers.pel\tloop\tearlier\n"
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            pel.program.show_facts(facts)
        self.assertEqual(out.getvalue().splitlines(), [
            "line 8: load: local",
            "line 2 of helpers.pel: loop: earlier",
            "line 12 of helpers.pel: loop: later",
        ])
        args = ("build", "--library", EXAMPLES / "zstd_frame.pel", "zstd_open")
        self.pel(*args, "-o", "plain.o")
        self.pel(*args, "--facts", "-o", "shown.o")
        self.assertEqual((self.work / "shown.o").read_bytes(), (self.work / "plain.o").read_bytes())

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

    def test_build_consults_the_tools_only_for_matching_sources(self):
        chosen = self.work / "chosen.pel"
        chosen.write_bytes(b"fn f(n: usize) -> usize { return n; }")
        cache = self.work / "cache"
        tool = BIN / "pel-core"
        verify.decide(cache, chosen.read_bytes(), "other tools", "0" * 64, "")
        with mock.patch.dict(os.environ, PEL_CACHE=str(cache)), mock.patch.object(verify, "tool_hashes", return_value=()) as hashes:
            self.assertIn("no check of it", verify.compiled(tool, chosen, self.work, "vectors"))
            with mock.patch.dict(os.environ, PEL_CACHE="0"):
                self.assertIn("no check of it", verify.compiled(tool, chosen, self.work))
            hashes.assert_not_called()
            self.assertIn("no check of it", verify.compiled(tool, chosen, self.work))
            hashes.assert_called_once_with(tool, BIN)
            chosen.write_bytes(chosen.read_bytes().replace(b"return n", b"return 0"))
            self.assertIn("no check of it", verify.compiled(tool, chosen, self.work))
            self.assertEqual(hashes.call_count, 1)

    def test_a_build_knows_a_check_with_another_search(self):
        """How long a check looked for invariants does not matter for what it accepted."""
        (self.work / "own.pel").write_text("pub fn own(args: &[u8]) -> usize with io { return args.len(); }\n")
        with mock.patch.dict(os.environ, PEL_CACHE=str(self.work / "cache")):
            self.assertIn("no check of it is known here", self.pel("build", "own.pel"))
            self.pel("check", "own.pel", "--find", "0")
            self.assertIn("the one that 'pel check' accepted here", self.pel("build", "own.pel"))
            with mock.patch.dict(os.environ, PEL_CACHE=str(self.work / "other")):
                self.assertIn("no check of it is known here", self.pel("build", "own.pel"))
            self.assertIn("the one that 'pel check' accepted here", self.pel("build", "own.pel"))

    def test_pel_build_writes_one_file(self):
        (self.work / "pair.pel").write_text(PAIR)
        text = self.pel("build", "pair.pel", status=2)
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
        text = self.pel("run", "odd.pel", status=2)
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
        self.assertIn("count: proved", said)
        words = (self.work / "words.pel").read_text()
        words = words.replace("result == after(s, s.len()).count", "result == words(s, s.len())")
        self.assertEqual(words.count("    return t.count;"), 1)
        for call, status in (("", 1), ("    agree(s, s.len());\n", 0)):
            (self.work / "both.pel").write_text(words.replace("    return t.count;", call + "    return t.count;"))
            self.pel("check", "both.pel", status=status)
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
        for line in ("for b in s { }", "for i in 0..=9 { }", "let a = if n == 0 { 1 } else { 2 };", "let f = |x| x;"):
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
        self.assertIn("'half' is private", self.pel("check", "f.pel", "half", "--out", "o", status=2))
        self.assertIn("no function or lemma 'third'", self.pel("check", "f.pel", "third", status=2))
        (self.work / "f.pel").write_text(text.replace("return a / 2;", "return a / 3;"))
        told = self.pel("check", "f.pel", status=1)
        self.assertIn("line 4: cannot prove postcondition", told)
        self.assertIn("work on it alone: pel check f.pel half", told)
        self.assertNotIn("work on it alone", self.pel("check", "f.pel", "half", status=1))
        (self.work / "f.pel").write_text(text.replace("result <= a", "result < a"))
        self.assertNotIn("work on it alone", self.pel("check", "f.pel", "twice", status=1))

    def test_a_lemma_by_its_name(self):
        """`pel check FILE LEMMA` proves a lemma that no function uses, and hands no claim on."""
        (self.work / "f.pel").write_text(
            "lemma small(a: usize)\n    requires a < 9\n    ensures a < 10\n{}\n"
            "lemma less(a: usize)\n    requires a < 8\n    ensures a < 10\n{ small(a); }\n"
            "pub fn f(a: usize) -> usize { return a; }\n"
        )
        said = self.pel("check", "f.pel", "less")
        self.assertRegex(said, r"(?m)^less: proved \(.*\)\n  checked with it: small$")
        self.assertNotIn("not proved", said)
        self.assertIn("'less' is a lemma", self.pel("check", "f.pel", "less", "--out", "x", status=2))
        self.assertIn("no function or lemma 'lest'", self.pel("check", "f.pel", "lest", status=2))

    def test_all_functions_of_a_library(self):
        """One command checks every function of a file against an archive, and a wrong one is named with its line in C."""
        (self.work / "skip.c").write_text(SKIP)
        (self.work / "end.c").write_text(END)
        flags = ("-O2", "-g", "-fno-vectorize", "-fno-slp-vectorize", "-fno-unroll-loops")
        subprocess.run(["clang", *flags, "-c", "skip.c", "end.c"], cwd=self.work, check=True)
        subprocess.run(["ar", "rcs", "libtext.a", "skip.o", "end.o"], cwd=self.work, check=True)
        (self.work / "text.pel").write_text(TEXT)
        done = self.pel("check", "text.pel", "--code", "libtext.a")
        self.assertRegex(done, r"text_skip: proved, \d+ bytes of machine code from libtext.a")
        self.assertRegex(done, r"text_end: proved, \d+ bytes of machine code from libtext.a")
        (self.work / "skip.c").write_text(SKIP.replace("i < n", "i <= n"))
        subprocess.run(["clang", *flags, "-c", "skip.c"], cwd=self.work, check=True)
        subprocess.run(["ar", "rcs", "libtext.a", "skip.o"], cwd=self.work, check=True)
        done = self.pel("check", "text.pel", "--code", "libtext.a", status=1)
        self.assertRegex(done, r"text_skip: not proved\n  skip\.c:[567]: error: libtext\.a cannot be followed")
        if "skip.c:7:" in done:
            self.assertRegex(done, r"skip\.c:7: error: libtext\.a cannot be followed along the source: a return at byte \d+ before a branch")
        self.assertIn("text_end: proved", done)
        subprocess.run(["ar", "rcs", "less.a", "skip.o"], cwd=self.work, check=True)
        done = self.pel("check", "text.pel", "--code", "less.a", status=1)
        self.assertIn("less.a: there is no function 'text_end' in it, only text_skip", done)
        self.assertIn("there is no function 'text_end'", self.pel("check", "text.pel", "text_end", "--code", "less.a", status=2))
        subprocess.run(["clang", *flags, "-flto", "-c", "skip.c", "-o", "later.o"], cwd=self.work, check=True)
        subprocess.run(["ar", "rcs", "later.a", "later.o"], cwd=self.work, check=True)
        self.assertIn("give the finished program, or build without -flto", self.pel("check", "text.pel", "--code", "later.a", status=2))

    def test_lines_of_foreign_code(self):
        """The line of the C source, read from object files of two systems and two forms of the table."""
        (self.work / "skip.c").write_text(SKIP)
        for flags in ((), ("-gdwarf-4",), ("-target", "aarch64-linux-gnu", "-ffreestanding"), ("-target", "aarch64-linux-gnu", "-ffreestanding", "-gdwarf-4", "-ffunction-sections")):
            with self.subTest(flags=flags):
                subprocess.run(["clang", "-O2", "-g", *flags, "-c", "skip.c"], cwd=self.work, check=True)
                found = lines.lines(self.work / "skip.o", "text_skip")
                self.assertEqual(lines.place(found, 0)[0], "skip.c" if "-gdwarf-4" in flags else str(self.work.resolve() / "skip.c"))
                self.assertEqual({row[2] for row in found if row[2]}, {5, 6, 7})
                begins = {row[0] for row in found if row[2] == 7}
                code = objects.code(self.work / "skip.o", "text_skip")
                self.assertIn(len(code) - 4, begins)
                subprocess.run(["ar", "rcs", "skip.a", "skip.o"], cwd=self.work, check=True)
                self.assertEqual(objects.macos(self.work / "skip.a", "text_skip"), "-target" not in flags and sys.platform == "darwin")
        subprocess.run(["clang", "-O2", "-c", "skip.c"], cwd=self.work, check=True)
        self.assertEqual(lines.lines(self.work / "skip.o", "text_skip"), [])

    def test_a_file_of_lemmas(self):
        text = "spec fn f(n: usize) -> usize { if n == 0 { 0 } else { f(n - 1) + 1 } }\n"
        text += "lemma same(n: usize)\n    ensures f(n) == n\n{ induction n; }\n"
        file = self.work / "only.pel"
        for more in ((), ("--lemmas",)):
            file.write_text(text)
            self.assertIn("lemmas: proved (same)", self.pel("check", "only.pel", *more))
            file.write_text(text.replace("f(n) == n", "f(n) == n + 1"))
            self.assertIn("lemmas: not proved", self.pel("check", "only.pel", *more, status=1))

    def test_a_status_has_eight_bits(self):
        """The page of a command says when another result than 0 can look like success."""
        text = "use files;\nuse system;\npub fn f(args: &[u8], room: &mut [u8]) -> usize with io\n    requires room.len() == 4096\n"
        text += "    ensures {}\n{{\n    let (n, error) = read_some(INPUT, room);\n    if error != 0 {{ return 1; }}\n    return 0;\n}}\n"
        for claim, warned in (("result != 0 ==> io.faults > old(io.faults)", True), ("result <= 1", False), ("result < 257", True), ("io.got >= old(io.got)", False)):
            with self.subTest(claim=claim):
                (self.work / "f.pel").write_text(text.format(claim))
                self.assertEqual("256 is 0 too" in self.pel("check", "f.pel"), warned)
        (self.work / "f.pel").write_text(text.format("result <= 1").replace("return 0;", "snapshot g = io.got; return 0;"))
        self.assertIn("'snapshot' keeps a whole slice", self.pel("check", "f.pel", status=1))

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
        self.assertIn("looks at the whole file", self.pel("check", "f.pel", "sum", "--unneeded", status=2))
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

    def test_only_snapshot_bindings_are_proof_pieces(self):
        text = """fn snapshot(a: &mut [u8]) -> usize { a[1] = a[0]; return 0; }
fn edit(snapshot: &mut [u8]) -> usize {
    snapshot earlier = snapshot;
    snapshot[0] = 7;
    snapshot(snapshot);
    return snapshot[0];
}"""
        source = unneeded.Source(text)
        self.assertEqual([source.told(p) for p in source.pieces], ["snapshot earlier = snapshot;"])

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

        pages = [p for p in ROOT.glob("*.md")] + [p for d in ("docs", "compiler", "core", "prover") for p in (ROOT / d).rglob("*.md")]
        self.assertGreater(len(pages), 20)
        for page in pages:
            text = re.sub(r"```.*?```", "", page.read_text(), flags=re.S)
            text = re.sub(r"`[^`\n]*`", "", text)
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
        """The printed claim holds each clause and each name of the contract, or there is an error."""
        text = "fn half(s: &[u8], a: usize) -> usize\n    requires a <= s.len()\n    example s.len() == 4, a == 2\n    ensures result <= s.len()\n{ return a; }"
        found = functions(text)["half"]
        self.assertEqual((found.requires, found.ensures), (["a <= s.len()"], ["result <= s.len()"]))
        for path in [*EXAMPLES.glob("*.pel"), *(CORE / "lib").glob("*.pel")]:
            with self.subTest(name=path.name):
                text = path.read_text()
                found = functions(text, *self.beside(path))
                public = re.findall(r"^pub fn (\w+)", text, re.M)
                self.assertEqual(list(found), public or list(found)[:1])
                for each in found.values():
                    self.assertIn("Not said", each.told())

    def beside(self, path):
        return list(self.named(path).values())

    def named(self, path):
        found = {}

        def visit(text):
            for name in re.findall(r"^use (\w+)[;:]", text, re.M):
                folders = [CORE / "lib", EXAMPLES, CORE / "tests"]
                folders = folders if path.parent in folders else [path.parent, *folders]
                files = [CORE / "system" / f"{verify.SYSTEM}.pel"] if name == "system" else [folder / f"{name}.pel" for folder in folders]
                if name not in found:
                    found[name] = next(file for file in files if file.exists()).read_text()
                    visit(found[name])

        visit(path.read_text())
        return found

    def heads(self, text):
        """The head of each function by another way than the printer: from the last bracket back."""
        token = r"""//[^\n]*|b"(?:\\.|[^"\\])*"|b'(?:\\.|[^'\\])*'|\w+|==>|\S"""
        marks = [m[0] for m in re.finditer(token, text) if not m[0].startswith("//")]
        starts = ("pub", "fn", "spec", "lemma", "const", "enum", "struct", "layout", "fold", "inline", "system", "use")
        depth, last = 0, 0
        for i, mark in enumerate(marks):
            depth += (mark in ("(", "[", "{")) - (mark in (")", "]", "}"))
            if depth or mark not in ("}", ";") or i + 1 < len(marks) and marks[i + 1] not in starts:
                continue
            part, last = marks[last : i + 1], i + 1
            part = part[part[0] == "pub" :]
            if part[0] != "fn":
                continue
            back, at = 1, len(part) - 1
            while mark == "}" and back:
                at -= 1
                back += (part[at] in (")", "]", "}")) - (part[at] in ("(", "[", "{"))
            yield part[1], part[2:at]

    def test_vector_code_of_another_compiler(self):
        """Right code is proved, and the same code with one other word is not."""
        codes = {
            "copy6": ("ad400420 ad000400 3dc00820 3d800800 d65f03c0", (3, "3d800c00")),
            "far": ("cb010008 f100811f 54000102 aa1f03e8 f8686829 f8286809 91002108 f100811f 54ffff81 d65f03c0 ad400420 ad000400 d65f03c0", (2, "54000002"), (11, "ad010400"), (10, "ad400c20")),
            "shr4": ("3dc00020 6f3d0400 3dc00041 6e211c00 3d800000 d65f03c0", (1, "6f3c0400")),
            "sub8": ("3dc00020 3dc00041 6e618400 3d800000 d65f03c0", (2, "4e618400")),
            "not16": ("3dc00020 6e205800 3d800000 d65f03c0", (1, "2e205800")),
            "grow8": ("6d400420 2f08a400 2f08a421 ad000400 d65f03c0", (1, "0f08a400")),
            "fill4": ("4e040c20 3d800000 d65f03c0", (0, "4e050c20")),
            "out1": ("3dc00020 9e660008 f9400429 f9000009 f9000408 d65f03c0", (4, "f9000428")),
            "indx": ("d2800208 3ce86820 3dc00021 3d800000 3ca86801 d65f03c0", (0, "d2800228")),
            "post6": ("3cc10420 3c810400 ad400420 ad000400 d65f03c0", (1, "3c808400")),
            "d3": ("fc408420 fc008400 6cc10420 6d000400 d65f03c0", (0, "fc410420")),
            "big4": ("4f004420 3d800000 d65f03c0", (0, "4f002420")),
            "set8": ("0f00e4e0 fd000000 d65f03c0", (0, "0f00e4c0")),
            "and8": ("fd400020 fd400041 0e211c00 fd000000 d65f03c0", (2, "2e211c00")),
            "sum2": ("3dc00000 5ef1b800 9e660000 d65f03c0", (1, "4ee08400")),
            "neg1": ("6f000400 3d800000 d65f03c0", (0, "4f000400")),
            "deal2": ("4c408020 6e211c00 3d800000 d65f03c0", (1, "4e218400")),
            "deal4": ("0cdf0020 2e221c00 fd000000 d65f03c0", (1, "2e211c00"), (0, "0cdf0420")),
            "row4": ("4c402820 4ea38400 3d800000 d65f03c0", (1, "4ea28400")),
            "row2": ("0cdfa420 6d000400 d65f03c0", (1, "6d000001")),
            "half": ("3dc00020 3dc00041 2e214002 6e204022 3d800002 d65f03c0", (2, "0e214002")),
            "wide": ("3dc00020 3dc00041 6e21c000 3d800000 d65f03c0", (2, "2e21c000")),
            "back": ("3dc00020 3d800000 39400002 121d1042 39000002 d65f03c0", (3, "12001842")),
            "apart": ("cb010002 d1000442 f100385f 54000089 3dc00020 3d800000 d65f03c0 d65f03c0", (3, "54000088")),
        }
        text = [".text"]
        sign = "_" if sys.platform == "darwin" else ""
        for name, (words, *others) in codes.items():
            words = words.split()
            wrong = [(f"_wrong{i}", [*words[:at], other, *words[at + 1 :]]) for i, (at, other) in enumerate(others)]
            for end, code in (("", words), *wrong):
                text += [f".globl {sign}{name}{end}", ".p2align 4"]
                text += [f".type {name}{end}, %function"] * (sign == "") + [f"{sign}{name}{end}:"]
                text += [f"  .long 0x{word}" for word in code]
                text += [f".size {name}{end}, .-{name}{end}"] * (sign == "")
        (self.work / "lanes.s").write_text("\n".join(text) + "\n")
        subprocess.run(["cc", "-c", "lanes.s", "-o", "lanes.o"], cwd=self.work, check=True)
        sources = re.split(r"(?=^pub fn )", LANES, flags=re.M)[1:]
        for source, name in zip(sources, codes, strict=True):
            with self.subTest(name=name):
                (self.work / f"{name}.pel").write_text(source)
                self.pel("check", f"{name}.pel", name, "--code", "lanes.o", "--write-contract", f"{name}.peli", "--out", name)
                self.pel("verify", name, f"{name}.peli")
                for i, _ in enumerate(codes[name][1:]):
                    wrong = f"{name}_wrong{i}"
                    (self.work / f"{wrong}.pel").write_text(source.replace(f"fn {name}(", f"fn {wrong}("))
                    self.assertIn(f"{wrong}: not proved", self.pel("check", f"{wrong}.pel", wrong, "--code", "lanes.o", status=1))

    def test_disjoint_shifted_bytes_match_a_machine_field(self):
        little = "(x[i + 3] << 24 | x[i + 2] << 16) | (x[i + 1] << 8 | x[i])"
        big = "x[i] << 24 | x[i + 1] << 16 | x[i + 2] << 8 | x[i + 3]"
        sign = "_" if sys.platform == "darwin" else ""
        for name, value, code in (("little", little, "ldr w0, [x0, x2]"), ("big", big, "ldr w8, [x0, x2]\nrev w0, w8")):
            text = [".text", f".globl {sign}{name}", ".p2align 2", f"{sign}{name}:", code, "ret"]
            if not sign:
                text.extend([f".type {name}, %function", f".size {name}, .-{name}"])
            (self.work / "word.s").write_text("\n".join(text) + "\n")
            subprocess.run(["cc", "-c", "word.s"], cwd=self.work, check=True)
            signature = f"fn {name}(x: &[u8], i: usize) -> usize"
            clauses = f"requires i <= x.len(), x.len() - i >= 4\n    ensures result < 4294967296, result == {value}"
            source = f"pub {signature}\n    {clauses}\n{{ return {value}; }}\n"
            (self.work / "source.pel").write_text(source)
            page = self.work / f"{name}.peli"
            page.write_text(f"{signature}\n    stack 0\n    {clauses};\n")
            self.pel("check", "source.pel", name, "--code", "word.o", "--contract", page, "--out", name)
            self.pel("verify", name, page)
            (self.work / "source.pel").write_text(source.replace("<< 8", "<< 7"))
            self.pel("check", "source.pel", name, "--code", "word.o", status=1)

    def test_stack_bound_for_a_contract_without_a_source(self):
        sign = "_" if sys.platform == "darwin" else ""
        for stem, code in (("leaf", "ret"), ("frame", "sub sp, sp, #16\nadd sp, sp, #16\nret")):
            text = [".text", f".globl {sign}same", ".p2align 2", f"{sign}same:", code]
            if not sign:
                text.extend([".type same, %function", ".size same, .-same"])
            (self.work / f"{stem}.s").write_text("\n".join(text) + "\n")
            subprocess.run(["cc", "-c", f"{stem}.s"], cwd=self.work, check=True)
        page = self.work / "same.peli"
        head = "fn same(stack: usize) -> usize\n    stack\n    0\n    ensures result == stack"
        page.write_text(head + ";\n")
        self.assertIn("also nothing on the stack", self.pel("check", page, "--code", "leaf.o", "--out", "leaf"))
        self.assertIn("accepted", self.pel("verify", "leaf", page))
        self.assertIn("uses 16 bytes", self.pel("check", page, "--code", "frame.o", status=1))
        page.write_text(head.replace("0", "16") + ";\n")
        self.pel("check", page, "--code", "frame.o", "--out", "frame")
        self.assertIn("accepted", self.pel("verify", "frame", page))
        page.write_text(head + ";\n")
        self.assertIn("refused", self.pel("verify", "frame", page, status=1))
        (self.work / "same.pel").write_text(f"pub {head} {{ return stack; }}\n")
        self.assertIn("is for contract files", self.pel("check", "same.pel", status=1))

    def test_code_of_another_compiler(self):
        (self.work / "search.pel").write_text("""spec fn pick(a: usize, b: usize) -> usize { if a < b { b } else { a } }

pub fn most(a: usize, b: usize) -> usize
    ensures result == pick(a, b)
{
    if a < b { return b; }
    return a;
}

pub fn next(a: usize) -> usize
    requires a < 9
    ensures result == a + 1
{
    return a + 1;
}
""")
        codes = {"most": "eb01001f 9a818000 d65f03c0", "wrong": "eb01001f 9a813000 d65f03c0", "vector": "1e602820 d65f03c0", "stack": "a9bf7bfd a8c17bfd d65f03c0", "constant": "90000008 d65f03c0", "sum": "d28000e8 9b002020 d65f03c0", "less": "d28000c8 9b002020 d65f03c0", "spare": "eb01001f 9a818010 aa1003e0 d65f03c0", "worse": "eb01001f 9a813010 aa1003e0 d65f03c0", "saved": "eb01001f 9a818013 aa1303e0 d65f03c0", "inside": "eb01005f 54000062 38626800 d65f03c0", "loose": "eb01005f 54000063 38626800 d65f03c0"}
        text = [".text"]
        for name, words in codes.items():
            sign = "_" if sys.platform == "darwin" else ""
            text += [f".globl {sign}{name}", ".p2align 4"]
            text += [f".type {name}, %function"] * (sign == "") + [f"{sign}{name}:"]
            text += [f"  .long 0x{word}" for word in words.split()]
            text += ["  .long 0xa9bf7bfd", "  .long 0x910003fd", f"  bl {sign}abort"] * (name in ("inside", "loose"))
            text += [f".size {name}, .-{name}"] * (sign == "")
        text += [".data", f".globl {sign}next", f"{sign}next:", "  .long 0"]
        (self.work / "search.s").write_text("\n".join(text) + "\n")
        subprocess.run(["cc", "-c", "search.s", "-o", "search.o"], cwd=self.work, check=True)
        self.assertEqual(objects.code(self.work / "search.o", "most").hex(), "1f0001eb0080819ac0035fd6")
        page = ("--contract", "most.peli", "--out", "proof")
        self.pel("check", "search.pel", "most", "--write-contract", "most.peli")
        done = self.pel("check", "search.pel", "most", "--code", "search.o", *page)
        self.assertIn("12 bytes of machine code from search.o", done)
        self.assertEqual((self.work / "proof/body.bin").read_bytes(), objects.code(self.work / "search.o", "most"))
        self.pel("verify", "proof", "most.peli")
        spare = (self.work / "search.pel").read_text().replace("fn most", "fn spare")
        (self.work / "spare.pel").write_text(spare)
        self.pel("check", "spare.pel", "spare", "--code", "search.o", "--write-contract", "spare.peli", "--out", "spares")
        self.pel("verify", "spares", "spare.peli")
        inside = "pub fn inside(s: &[u8], i: usize) -> usize requires i < s.len() ensures result == s[i] { return s[i]; }"
        (self.work / "inside.pel").write_text(inside)
        (self.work / "loose.pel").write_text(inside.replace("inside", "loose"))
        done = self.pel("check", "inside.pel", "--code", "search.o", "--write-contract", "inside.peli", "--out", "insides")
        self.assertIn("16 bytes of machine code from search.o", done)
        done = self.pel("check", "loose.pel", "--code", "search.o", status=1)
        self.assertIn("search.o cannot be followed along the source: the branch at byte 4 leaves the code, and the source does not exclude it", done)
        (self.work / "main.c").write_text("int main(void) { return 0; }\n")
        subprocess.run(["cc", "main.c", "search.o", "-o", "app"], cwd=self.work, check=True)
        done = self.pel("verify", "insides", "inside.peli", "--program", "app")
        self.assertRegex(done, "the function 'inside' in app begins with this code, at byte [0-9]+\n  until it returns, a call of 'inside' that keeps the conditions of the claim runs only this code; the 12 bytes behind it are not proved")
        for name, words in (("wrong", "does not do what the source says"), ("vector", "cannot .*: the word 1e602820 at byte 0 uses a vector or float register"), ("stack", "cannot .*: the word a9bf7bfd at byte 0 uses the stack"), ("constant", "cannot .*: the word 90000008 at byte 0 takes an address outside of the code"), ("worse", "does not do what the source says"), ("saved", "cannot .*: the code writes register 19 at byte 4")):
            with self.subTest(name=name):
                source = (self.work / "search.pel").read_text().replace("fn most", f"fn {name}")
                (self.work / f"{name}.pel").write_text(source)
                done = self.pel("check", f"{name}.pel", name, "--code", "search.o", status=1)
                self.assertRegex(done, f"{name}: not proved\n  search.o {words}")
        plain = "pub fn sum(a: usize, b: usize) -> usize requires a < 9, b < 9 ensures result == a * b + 7 { return a * b + 7; }"
        (self.work / "sum.pel").write_text(plain)
        (self.work / "less.pel").write_text(plain.replace("sum", "less"))
        self.assertIn("--code with --out takes --contract", self.pel("check", "sum.pel", "--code", "search.o", "--out", "sums", status=2))
        self.assertIn("reads only its own code", self.pel("check", "sum.pel", "--code", "search.o"))
        self.pel("check", "sum.pel", "--code", "search.o", "--write-contract", "sum.peli", "--out", "sums")
        self.pel("verify", "sums", "sum.peli")
        self.assertIn("less: not proved\n  search.o ", self.pel("check", "less.pel", "--code", "search.o", status=1))
        for file, name, words in (
            ("search.o", "next", "search.o: there is no function 'next' in it, only constant, inside, less, loose, most, saved, spare, stack, ..."),
            ("search.pel", "most", "search.pel: the file is no object file, archive or program for 64-bit ARM"),
        ):
            with self.subTest(file=file, name=name):
                self.assertIn(words, self.pel("check", "search.pel", name, "--code", file, status=2))
        done = self.pel("check", "search.pel", "--code", "search.o", status=1)
        self.assertIn("most: proved, 12 bytes", done)
        self.assertIn("next: not proved\n  search.o: there is no function 'next' in it", done)

    def test_a_small_signed_number_from_c(self):
        """A caller in C fills 32 bits for an int, so a claim about all 64 bits is refused for given code."""
        sign = "_" if sys.platform == "darwin" else ""
        text = [".text"]
        for name, words in (("wide", "ret"), ("turn", "sxtw x0, w0; ret")):
            text += [f".globl {sign}{name}", ".p2align 4", f".type {name}, %function" * (sign == ""), f"{sign}{name}:", *words.split("; "), f".size {name}, .-{name}" * (sign == "")]
        (self.work / "all.s").write_text("\n".join(text) + "\n")
        subprocess.run(["cc", "-c", "all.s", "-o", "all.o"], cwd=self.work, check=True)
        (self.work / "wide.s").write_text("\n".join(text[: text.index("ret") + 2]) + "\n")
        self.link_program("wide")
        wide = "pub fn wide(x: i32) -> i64 ensures result == x { return x; }\n"
        (self.work / "wide.pel").write_text(wide)
        (self.work / "wide.peli").write_text("fn wide(x: i32) -> i64 ensures result == x;\n")
        (self.work / "pair.peli").write_text("struct Pair { size: usize, by: i16 }\nfn wide(x: Pair) -> i64 ensures result == 0;\n")
        said = "x is an i32 in {}, and that claim asks the caller for all 64 bits. A caller in C fills 32 at most: write 'x: u32' and '(x as i32)'"
        for more in ([], ["--python"]):
            self.assertIn(said.format("wide.pel"), self.pel("check", "wide.pel", "--code", "all.o", *more, status=1))
            self.assertIn(said.format("wide.peli"), self.pel("check", "wide.peli", "--code", "all.o", *more, status=1))
            self.assertIn(said.format("wide.peli"), self.pel("check", "wide.pel", "--code", "all.o", "--contract", "wide.peli", *more, status=1))
        self.assertIn("x.by is an i16", self.pel("check", "pair.peli", "--code", "all.o", status=1))
        (self.work / "turn.peli").write_text("fn turn(x: u32) -> i64 ensures result == (x as i32);\n")
        done = self.pel("check", "turn.peli", "--code", "all.o", "--python")
        self.assertIn("turn: proved, 8 bytes", done)
        self.assertNotIn("the caller fills", done)
        duty = "x is passed as int64_t: the caller fills all 64 bits"
        self.assertIn(duty, self.pel("check", "wide.pel", "wide", "--out", "bundle"))
        self.assertIn(duty, self.pel("check", "wide.pel", "wide", "--contract", "wide.peli", "--out", "compact"))
        for bundle, file in (("bundle", "wide.pel"), ("compact", "wide.peli")):
            for more in ([], ["--python"]):
                self.assertIn(duty, self.pel("verify", bundle, file, *more))
            done = self.pel("verify", bundle, file, "--program", "app")
            self.assertIn(duty, done)
            self.assertIn("the function 'wide' in app is exactly this code", done)

    def test_a_struct_by_value_from_c(self):
        """C puts small fields into one register and passes a large struct as a pointer, so such claims are refused for given code."""
        sign = "_" if sys.platform == "darwin" else ""
        text = [".text", f".globl {sign}last", ".p2align 4", ".type last, %function" * (sign == ""), f"{sign}last:", "mov x0, x{}", "ret", ".size last, .-last" * (sign == "")]
        for at, parts, head, right in (
            (2, "a: u64, b: u64, c: u64", "fn last(q: Q) -> usize ensures result == q.c", False),
            (1, "a: u32, c: u32", "fn last(q: Q) -> usize ensures (result as u32) == q.c", False),
            (0, "a: [u32; 2]", "fn last(q: Q) -> usize ensures result == 0", False),
            (0, "a: u64", "fn last(q: [u64; 3]) -> usize ensures result == 0", False),
            (1, "a: i64, c: i64", "fn last(q: Q) -> i64 ensures result == q.c", True),
            (0, "c: i64", "fn last(q: Q) -> i64 ensures result == q.c", True),
        ):
            with self.subTest(parts=parts, head=head):
                (self.work / "last.s").write_text("\n".join(text).format(at) + "\n")
                subprocess.run(["cc", "-c", "last.s"], cwd=self.work, check=True)
                (self.work / "last.peli").write_text(f"struct Q {{ {parts} }}\n{head};\n")
                done = self.pel("check", "last.peli", "--code", "last.o", status=int(not right))
                self.assertIn("last: proved" if right else "C passes q of last in last.peli in another way", done)
        for head, words in (
            ("fn last(q: u8x16, x: usize) -> usize", "C passes a vector in v0 to v7"),
            ("fn last(x: usize) -> u32x4", "C passes a vector in v0 to v7"),
            ("struct Q { a: [u8; 2] }\nfn last(x: usize) -> Q", "C passes the result of last"),
            ("fn last(x: usize) -> (u32, bool)", "C passes the result of last"),
            ("fn last(x: usize) -> (u32, u64)", None),
            ("fn last(x: [u8; 1], y: [u64; 2]) -> i16", None),
            ("const N: usize = 2;\nfn last(x: [u64; N + 1]) -> usize", "C passes x of last"),
            ("const N: usize = 2;\nfn last(x: [u32; 2 * N]) -> usize", "C passes x of last"),
            ("fn last(x: [u32; (2)]) -> usize", "C passes x of last"),
            ("struct Q { a: [u32; 1 + 1] }\nfn last(x: Q) -> usize", "C passes x of last"),
            ("struct P { a: u8 }\nstruct Q { a: P, b: [P; 1] }\nfn last(x: Q) -> usize", "C passes x of last"),
            ("enum E { A, B }\nfn last(x: [E; 2]) -> usize", "C passes x of last"),
            ("enum E { A, B }\nfn last(x: E, y: bool, z: [u64; 1 + 1]) -> E", None),
            ("struct Q { a: [i16; 1] }\nfn last(x: Q) -> usize", "is an i16 in last.peli"),
        ):
            with self.subTest(head=head), self.assertRaisesRegex(pel.Refused, words) if words else contextlib.nullcontext():
                pel.fitting(functions(head + ";\n")["last"], "last.peli")

    def test_a_claim_says_what_c_passes_in_another_way(self):
        behind = "in another way, and then also what stands behind"
        for head, words in (
            ("s: &[u8], x: [u64; 3]) -> usize", [f"this code takes s in x0 and x1 and x in x2, x3 and x4, one number each. C passes x {behind}"]),
            ("a: [u64; 6], b: usize, c: [u64; 2]) -> usize", [f"this code takes a in x0, x1, x2, x3, x4 and x5, b in x6 and c in x7 and place 0 on the stack, one number each. C passes a and c {behind}"]),
            ("a: &[u8], b: &[u8], c: &[u8], d: usize, e: [u64; 2]) -> usize", [f"this code takes a in x0 and x1, b in x2 and x3, c in x4 and x5, d in x6 and e in x7 and place 0 on the stack, one number each. C passes e {behind}"]),
            ("a: &[u8], b: &[u8], c: &[u8], d: usize, e: &[u8]) -> usize", []),
            ("p: &[u8; 4], x: usize) -> (u32, bool)", ["this code gives the result back in x0 and x1, one number each. C returns a struct with such numbers in another way"]),
            ("p: &[u8; 4], x: i8, y: [u64; 2]) -> (u32, u64)", []),
        ):
            with self.subTest(head=head):
                back = "(0, true)" if "bool" in head else "(0, 0)" if "(u32" in head else "0"
                self.assertEqual([*functions(f"pub fn f({head} {{ return {back}; }}\n")["f"].places()], words)
        vector = [*functions("fn f(x: u8x16, y: usize) -> usize;\n")["f"].places()]
        self.assertEqual(vector, [f"this code takes nothing for x, which takes the place of x0 and y in x1, one number each. C passes x {behind}"])
        (self.work / "plain.pel").write_text("pub fn plain(x: [u64; 3]) -> usize ensures result == x[2] { return x[2]; }\n")
        self.pel("check", "plain.pel", "--out", "plain")
        self.assertIn("For a caller in C: this code takes x in x0, x1 and x2, one number each", self.pel("verify", "plain", "plain.pel"))

    def test_io_uses_the_platform_entry(self):
        if os.uname().machine not in ("arm64", "aarch64"):
            self.skipTest("native AArch64 required")
        arguments = ", ".join(f"p{i}: usize" for i in range(8))
        source = f"""use files;
use system;

pub fn receive({arguments}, dst: &mut [u8]) -> (usize, error) with io
    stack 4096
    ensures result.0 <= dst.len(), result.1 != 0 ==> result.0 == 0,
        io.got == old(io.got) + result.0,
        forall j in 0..result.0: dst[j] == io.input[old(io.got) + j]
{{
    let (n, err) = read_some(INPUT, dst);
    return (n, err);
}}
"""
        (self.work / "receive.pel").write_text(source)
        self.pel("build", "--library", "receive.pel")
        header = (self.work / "receive.h").read_text()
        self.assertIn("the 16 bytes starting there are readable", header)
        (self.work / "caller.c").write_text(
            '#include "receive.h"\n'
            "int main(void) {\n"
            "    uint8_t buf[] = {1, 2, 3, 4};\n"
            "    struct receive_result v = receive(0, 1, 2, 3, 4, 5, 6, 7, buf + 1, 2);\n"
            "    if (v.first != 2 || v.second != 0) return 1;\n"
            "    return buf[0] != 1 || buf[1] != 82 || buf[2] != 83 || buf[3] != 4;\n"
            "}\n"
        )
        subprocess.run(["cc", "-O2", "-Werror", "caller.c", "receive.o", "-o", "caller"], cwd=self.work, check=True)
        subprocess.run([self.work / "caller"], input=b"RST", check=True, timeout=10)
        self.pel("check", "receive.pel", "--out", "proof")
        program = self.work / "caller"
        data = program.read_bytes()
        body = (self.work / "proof/body.bin").read_bytes()
        self.assertEqual(data.count(body), 1)
        report = json.loads(self.pel("verify", "proof", "receive.pel", "--program", "caller", "--json", "--python"))
        self.assertTrue(report["accepted"])
        self.assertTrue(report["receipt"]["Python"])
        self.assertEqual(report["scope"], "component")
        self.assertEqual(report["program_status"], "open")
        self.assertEqual(report["program"]["name"], "receive")
        self.assertEqual(report["program"]["at"], data.index(body))
        bad = bytearray(data)
        bad[data.index(body)] ^= 1
        (self.work / "changed").write_bytes(bad)
        self.assertIn("does not contain the proved code", self.pel("verify", "proof", "receive.pel", "--program", "changed", status=1))
        (self.work / "receive.pel").write_text(source.replace("result.0 <= dst.len()", "result.0 < dst.len()"))
        self.assertIn("refused", self.pel("verify", "proof", "receive.pel", "--program", "caller", status=1))

    def test_io_thread_entry(self):
        source = """fn number(i: usize) -> u64
    ensures result == i
{
    return i;
}

pub fn team(args: &[u8], a: &mut [u64], spare: &mut [u8], text: &mut [u8], threads: &mut Threads) -> usize with io stack 32768
    ensures result == 0
{
    let mut part: [u64; 4];
    together i in 0..4
        ensures part[i] == i
    {
        part[i] = number(i);
    } stack 4096;
    return part[3] - 3;
}
"""
        row = functions(source)["team"]
        self.assertEqual(row.stacked, 0)
        self.assertIn("threads in x8 and x9", " ".join(row.places()))
        (self.work / "team.pel").write_text(source)
        self.pel("check", "team.pel", "--out", "proof")
        self.assertIn("conforms_crew ", (self.work / "proof/reference.thy").read_text())
        claim = self.pel("verify", "proof", "team.pel", "--python")
        self.assertIn("the thread launcher", claim)
        self.assertIn("if the function returns", claim)
        self.assertIn("whether all threads finish", claim)
        self.assertNotIn("never hangs", claim)
        self.assertNotIn("always returns", claim)
        self.assertIn("needs the thread launcher", self.pel("build", "--library", "team.pel", status=2))
        self.assertFalse((self.work / "team.o").exists())
        if os.uname().machine not in ("arm64", "aarch64"):
            return
        for flags in ([], ["--checks"]):
            with self.subTest(flags=flags):
                self.pel("build", "team.pel", *flags, "-o", "team")
                subprocess.run([self.work / "team"], check=True, timeout=10)

    def test_io_word_counts(self):
        if os.uname().machine not in ("arm64", "aarch64"):
            self.skipTest("native AArch64 required")
        objects, headers, calls = [], [], []
        for count in range(8, 13):
            name = f"take{count}"
            parameters = ", ".join(f"p{i}: usize" for i in range(count))
            last = f"p{count - 1}"
            source = f"pub fn {name}({parameters}) -> usize with io\n    ensures result == {last}\n{{\n    return {last};\n}}\n"
            (self.work / f"{name}.pel").write_text(source)
            self.pel("build", "--library", f"{name}.pel")
            header = (self.work / f"{name}.h").read_text()
            if count == 8:
                self.assertNotIn("the stack pointer", header)
            else:
                self.assertIn(f"the {8 * (count - 8)} bytes starting there are readable", header)
            objects.append(f"{name}.o")
            headers.append(f'#include "{name}.h"')
            numbers = ", ".join(str(i * 101) for i in range(count))
            calls.append(f"    if ({name}({numbers}) != {(count - 1) * 101}) return {count};")
        caller = [*headers, "int main(void) {", *calls, "    return 0;", "}", ""]
        (self.work / "caller.c").write_text("\n".join(caller))
        subprocess.run(["cc", "-O2", "-Werror", "caller.c", *objects, "-o", "caller"], cwd=self.work, check=True)
        subprocess.run([self.work / "caller"], check=True, timeout=10)

    def test_a_claim_includes_incoming_stack_words(self):
        (self.work / "split.pel").write_text(
            "pub fn split(a: usize, b: usize, c: usize, d: usize, e: usize, f: usize, g: usize, p: [u64; 2]) -> usize "
            "ensures result == p[0] { return p[0]; }\n"
        )
        made = self.pel("check", "split.pel", "--out", "split")
        read = self.pel("verify", "split", "split.pel")
        for text in (made, read):
            self.assertIn("the stack pointer is a multiple of 16 and the 8 bytes starting there are readable", text)
            self.assertIn("it reads only the last argument word on the stack and writes nothing", text)
            self.assertNotIn("reads no memory", text)
        self.assertIn("p in x7 and place 0 on the stack", read)

        pages = functions((CORE / "tests/proved_arguments.pel").read_text())
        self.assertIn("the 8 bytes starting there are readable", pages["nine"].header())
        self.assertIn("out and the last 2 argument words on the stack and writes only out", pages["fill"].told())
        far = pages["far"].told()
        self.assertIn("the 56 bytes starting there are readable", far)
        self.assertIn("the last 7 argument words on the stack and its own code", far)
        self.assertIn("with up to 64 bytes below the stack pointer", far)
        for head in (
            "p: &[u8; 4], x: [u64; 7]) -> usize",
            "p: &[u8; n], n: usize, x: [u64; 6]) -> usize",
            "p: &[u8], x: [u64; 6], ghost y: usize) -> usize ensures result <= y",
        ):
            with self.subTest(head=head):
                text = functions(f"pub fn eight({head} {{ return 0; }}\n")["eight"].told()
                self.assertNotIn("on the stack", text)
                self.assertNotIn("the stack pointer", text)

    def test_a_contract_alone_for_given_code(self):
        codes = {
            "most": "eb01001f 9a818000 d65f03c0", "wrong": "eb01001f 9a813000 d65f03c0", "above": "eb01001f 9a9f97e0 d65f03c0",
            "vector": "4ee18400 d65f03c0", "loose": "f8627800 d65f03c0", "both": "8b010002 cb010001 aa0203e0 d65f03c0", "turns": "aa0103e0 b4000061 d1000421 b5ffffe1 d65f03c0", "swapped": "8b010002 cb000021 aa0203e0 d65f03c0",
        }
        sign = "_" if sys.platform == "darwin" else ""
        text = [".text"]
        for name, words in codes.items():
            text += [f".globl {sign}{name}", ".p2align 4", f"{sign}{name}:"]
            text += [f".type {name}, %function"] * (sign == "") + [f"  .long 0x{word}" for word in words.split()]
            text += [f".size {name}, .-{name}"] * (sign == "")
        (self.work / "all.s").write_text("\n".join(text) + "\n")
        subprocess.run(["cc", "-c", "all.s", "-o", "all.o"], cwd=self.work, check=True)
        most = "fn most(a: usize, b: usize) -> usize\n    ensures result >= a, result >= b, result == a || result == b;\n"
        pages = {
            "most": most, "wrong": most.replace("most", "wrong"), "vector": most.replace("most", "vector"),
            "above": "fn above(a: usize, b: usize) -> bool ensures result == (a > b);\n",
            "loose": "fn loose(s: &[u64], i: usize) -> u64 requires i <= s.len();\n",
            "both": "fn both(a: usize, b: usize) -> (usize, usize) requires a < 100, b <= a ensures result.0 == a + b, result.1 == a - b;\n",
        }
        pages["swapped"] = pages["both"].replace("both", "swapped")
        for name, page in pages.items():
            (self.work / f"{name}.peli").write_text(page)
        for name in ("most", "above", "both"):
            with self.subTest(name=name):
                self.assertIn("bytes of machine code from all.o", self.pel("check", f"{name}.peli", "--code", "all.o", "--out", name))
                self.assertEqual((self.work / name / "body.bin").read_bytes(), objects.code(self.work / "all.o", name))
                self.pel("verify", name, f"{name}.peli")
        self.pel("check", "most.peli", "most", "--code", "all.o")
        (self.work / "less.peli").write_text(most.replace("result >= b", "result > b"))
        self.pel("verify", "most", "less.peli", status=1)
        for name, words in (("wrong", "line 2: cannot prove postcondition (a >= b)"), ("swapped", "line 1: cannot prove postcondition ("), ("vector", "all.o cannot be followed from the contract alone: byte 0 reads register v0, which holds no known value"), ("loose", "line 1: cannot prove access (i < s.len())")):
            with self.subTest(name=name):
                done = self.pel("check", f"{name}.peli", "--code", "all.o", status=1)
                self.assertIn(f"{name}: not proved\n  {words}", done)
                self.assertNotIn("the source", done)
        (self.work / "two.peli").write_text(pages["above"] + pages["wrong"])
        done = self.pel("check", "two.peli", "--code", "all.o", status=1)
        self.assertIn("above: proved, 12 bytes of machine code from all.o", done)
        self.assertIn("wrong: not proved", done)
        self.pel("check", "two.peli", "above", "--code", "all.o")
        self.pel("check", "two.peli", "wrong", "--code", "all.o", status=1)
        (self.work / "good.peli").write_text(pages["above"] + most)
        done = self.pel("check", "good.peli", "--code", "all.o")
        self.assertEqual(done.count(": proved, 12 bytes"), 2)
        self.assertIn("--out takes a contract file with one function", self.pel("check", "good.peli", "--code", "all.o", "--out", "good", status=2))
        (self.work / "turns.peli").write_text("fn turns(s: &[u8]) -> usize ensures result <= s.len();\n")
        self.assertIn("the code has a loop whose number of turns is not fixed, and that still needs the function written in Pel", self.pel("check", "turns.peli", "--code", "all.o", status=1))
        for more, words in (
            ((), "most.peli is a contract without code: name the code with --code"),
            (("other", "--code", "all.o"), "most.peli has no function or lemma 'other'"),
            (("--code", "all.o", "--contract", "most.peli"), "is the contract already, leave out --contract"),
            (("--code", "all.o", "--write-contract", "new.peli"), "is the contract already, leave out --contract"),
            (("--code", "most.peli"), "most.peli: the file is no object file"),
        ):
            with self.subTest(words=words):
                self.assertIn(words, self.pel("check", "most.peli", *more, status=2))

    def test_a_loop_of_known_turns_from_a_contract_alone(self):
        fill = "mov x9, #0\n1: str w1, [x0, x9]\nadd x9, x9, #4\ncmp x9, #16\nb.ne 1b\nret"
        find = "mov x9, #0\n1: ldrb w8, [x0, x9]\ncbz w8, 2f\nadd x9, x9, #1\ncmp x9, #8\nb.ne 1b\n2: mov x0, x9\nret"
        join = "ldrb w8, [x0]\nldrb w9, [x0, #1]\nldrb w10, [x0, #2]\nldrb w11, [x0, #3]\norr x8, x8, x9, lsl #8\norr x8, x8, x10, lsl #16\norr x0, x8, x11, lsl #24\nret"
        back = "add x2, x1, #7\nmov x3, x0\nadd x4, x0, #8\n1: ldrb w5, [x2], #-1\nstrb w5, [x3], #1\ncmp x3, x4\nb.ne 1b\nret"
        pages = {
            "fill": "fn fill(h: &mut [u32; 4], x: u32) -> usize ensures forall i in 0..4: h[i] == x;\n",
            "find": "fn find(s: &[u8; 8]) -> usize ensures result <= 8, forall i in 0..8: i < result ==> s[i] != 0, result < 8 ==> s[result] == 0;\n",
            "join": "fn join(s: &[u8; 4]) -> u64 ensures result == s[0] + 256 * s[1] + 65536 * s[2] + 16777216 * s[3];\n",
            "back": "fn back(d: &mut [u8; 8], s: &[u8; 8]) -> usize ensures forall i in 0..8: d[i] == s[7 - i];\n",
        }
        good = {"fill": fill, "find": find, "join": join, "back": back}
        wrong = (
            ("fill", "#16", "#12", "cannot prove postcondition"),
            ("fill", "#16", "#20", "cannot prove access (4 < 4)"),
            ("fill", "x9, #4", "x9, #8", "cannot prove postcondition"),
            ("fill", "b.ne", "b.eq", "cannot prove postcondition"),
            ("fill", "x9, x9, #4", "x9, x9, #0", "a loop whose number of turns is not fixed"),
            ("find", "cbz", "cbnz", "cannot prove postcondition"),
            ("find", "#8", "#9", "cannot prove postcondition (9 <= 8)"),
            ("find", "mov x9, #0", "mov x9, #1", "cannot prove postcondition"),
            ("join", "lsl #16", "lsl #17", "cannot prove postcondition"),
            ("join", "x9, lsl #8", "x10, lsl #8", "cannot prove postcondition"),
            ("back", "x1, #7", "x1, #8", "cannot prove postcondition"),
            ("back", "], #-1", "], #1", "cannot prove postcondition"),
            ("back", "x3, x0\nadd x4, x0", "x3, x1\nadd x4, x1", "write outside the declared ranges"),
        )
        sign = "_" if sys.platform == "darwin" else ""

        def tried(name, body, status):
            kind = "" if sign else f".type {name}, %function\n"
            size = "" if sign else f".size {name}, .-{name}\n"
            (self.work / "loop.s").write_text(f".text\n.globl {sign}{name}\n.p2align 4\n{kind}{sign}{name}:\n{body}\n{size}")
            subprocess.run(["cc", "-c", "loop.s", "-o", "loop.o"], cwd=self.work, check=True)
            return self.pel("check", f"{name}.peli", "--code", "loop.o", status=status)

        for name, body in good.items():
            (self.work / f"{name}.peli").write_text(pages[name])
            with self.subTest(name=name):
                self.assertIn(f"{name}: proved", tried(name, body, 0))
        for name, old, new, words in wrong:
            with self.subTest(name=name, new=new):
                body = good[name].replace(old, new)
                self.assertNotEqual(body, good[name])
                done = tried(name, body, 1)
                self.assertIn(f"{name}: not proved", done)
                self.assertIn(words, done)
                self.assertNotIn("the source", done)

    def test_bytes_in_either_order_from_a_contract_alone(self):
        pages = {
            "big": "fn big(s: &[u8; 4]) -> u32 ensures result == s[3] + 256 * s[2] + 65536 * s[1] + 16777216 * s[0];\n",
            "put": "fn put(d: &mut [u8; 8], x: u64) -> usize ensures d[0] == x / 72057594037927936, d[6] == (x / 256) % 256, d[7] == x % 256;\n",
            "low": "fn low(d: &mut [u8; 4], x: u32) -> usize ensures d[1] == (x / 256) % 256, d[3] == x / 16777216;\n",
            "pair": "fn pair(s: &[u8; 2]) -> u32 ensures result == 256 * s[0] + s[1];\n",
        }
        good = {
            "big": "ldr w8, [x0]\nrev w0, w8\nret", "put": "rev x8, x1\nstr x8, [x0]\nret",
            "low": "str w1, [x0]\nret", "pair": "ldrh w8, [x0]\nrev16 w0, w8\nret",
        }
        wrong = (
            ("big", "rev w0", "rev16 w0"), ("big", "rev w0, w8", "mov w0, w8"), ("put", "rev x8, x1", "mov x8, x1"),
            ("low", "str w1", "strh w1"), ("pair", "rev16 w0", "rev w0"), ("pair", "ldrh", "ldrb"),
        )
        sign = "_" if sys.platform == "darwin" else ""

        def tried(name, body, status):
            kind = "" if sign else f".type {name}, %function\n"
            size = "" if sign else f".size {name}, .-{name}\n"
            (self.work / "order.s").write_text(f".text\n.globl {sign}{name}\n.p2align 4\n{kind}{sign}{name}:\n{body}\n{size}")
            subprocess.run(["cc", "-c", "order.s", "-o", "order.o"], cwd=self.work, check=True)
            return self.pel("check", f"{name}.peli", "--code", "order.o", status=status)

        for name, body in good.items():
            (self.work / f"{name}.peli").write_text(pages[name])
            with self.subTest(name=name):
                self.assertIn(f"{name}: proved", tried(name, body, 0))
        for name, old, new in wrong:
            with self.subTest(name=name, new=new):
                body = good[name].replace(old, new)
                self.assertNotEqual(body, good[name])
                self.assertIn("line 1: cannot prove postcondition", tried(name, body, 1))

    def test_a_comparison_without_a_branch_from_a_contract_alone(self):
        page = "fn same(a: &[u8; 8], b: &[u8; 8]) -> u32 ensures result <= 1, forall i in 0..8: result == 1 ==> a[i] == b[i];\n"
        good = "mov x3, #0\nmov w4, #0\n1: ldrb w2, [x0, x3]\nldrb w5, [x1, x3]\nadd x3, x3, #1\neor w2, w2, w5\norr w4, w4, w2\ncmp x3, #8\nb.ne 1b\ncmp w4, #0\ncset w0, eq\nret"
        wrong = (("orr w4, w4, w2", "and w4, w4, w2"), ("orr w4, w4, w2", "mov w4, w2"), ("eor w2, w2, w5", "orr w2, w2, w5\neor w2, w2, w5"), ("cset w0, eq", "cset w0, ne"), ("cmp x3, #8", "cmp x3, #7"))
        sign = "_" if sys.platform == "darwin" else ""
        (self.work / "same.peli").write_text(page)

        def tried(body, status):
            kind = "" if sign else ".type same, %function\n"
            size = "" if sign else ".size same, .-same\n"
            (self.work / "same.s").write_text(f".text\n.globl {sign}same\n.p2align 4\n{kind}{sign}same:\n{body}\n{size}")
            subprocess.run(["cc", "-c", "same.s", "-o", "same.o"], cwd=self.work, check=True)
            return self.pel("check", "same.peli", "--code", "same.o", status=status)

        self.assertIn("same: proved", tried(good, 0))
        for old, new in wrong:
            with self.subTest(new=new):
                body = good.replace(old, new)
                self.assertNotEqual(body, good)
                self.assertIn("line 1: cannot prove postcondition", tried(body, 1))
        (self.work / "same.peli").write_text(page.replace("result <= 1, ", "").replace("result == 1", "result == 0"))
        less = good.replace("cmp w4, #0\ncset w0, eq", "sub w0, w4, #1\nubfx w0, w0, #8, #1\nsub w0, w0, #1")
        self.assertIn("same: proved", tried(less, 0))
        for old, new in (("w4, #1", "w4, #2"), ("#8, #1", "#0, #1"), ("w0, w0, #1", "w0, w0, #0")):
            with self.subTest(new=new):
                body = less.replace(old, new)
                self.assertNotEqual(body, less)
                self.assertIn("line 1: cannot prove postcondition", tried(body, 1))

    def test_a_member_of_a_set_of_numbers_from_a_contract_alone(self):
        pages = [
            "fn has(k: usize) -> usize requires k < 32 ensures result != 0 ==> (1 << k) & 64608 != 0, result == 0 ==> (1 << k) & 64608 == 0;\n",
            "fn has(k: usize) -> usize requires k < 32 ensures result == (64608 >> k) & 1;\n",
        ]
        down = "mov w1, #64608\nasr w0, w1, w0\nand w0, w0, #1\nret"
        up = "mov w1, #1\nlsl w0, w1, w0\nmov w1, #64608\ntst w0, w1\ncset w0, ne\nret"
        wrong = (
            (down, "#64608", "#64607"),
            (down, "and w0, w0, #1", "and w0, w0, #2"),
            (down, "asr w0, w1, w0", "add w0, w0, #1\nasr w0, w1, w0"),
            (up, "#64608", "#64609"),
            (up, "cset w0, ne", "cset w0, eq"),
            (up, "mov w1, #1\n", "mov w1, #2\n"),
        )
        sign = "_" if sys.platform == "darwin" else ""

        def tried(page, body, status):
            (self.work / "has.peli").write_text(page)
            kind = "" if sign else ".type has, %function\n"
            size = "" if sign else ".size has, .-has\n"
            (self.work / "has.s").write_text(f".text\n.globl {sign}has\n.p2align 4\n{kind}{sign}has:\n{body}\n{size}")
            subprocess.run(["cc", "-c", "has.s", "-o", "has.o"], cwd=self.work, check=True)
            return self.pel("check", "has.peli", "--code", "has.o", status=status)

        for page in pages:
            for body in (down, up, down.replace("asr", "lsr")):
                with self.subTest(page=page, body=body):
                    self.assertIn("has: proved", tried(page, body, 0))
            for good, old, new in wrong:
                with self.subTest(page=page, new=new):
                    body = good.replace(old, new)
                    self.assertNotEqual(body, good)
                    self.assertIn("line 1: cannot prove postcondition", tried(page, body, 1))
        far = pages[0].replace("k < 32", "k < 40")
        self.assertIn("has: not proved", tried(far, down, 1))
        self.assertIn("has: not proved", tried(far, up, 1))

    def test_constants_beside_given_code(self):
        mac = sys.platform == "darwin"
        sign, far, low = ("_", "own_table@PAGE", "own_table@PAGEOFF") if mac else ("", "own_table", ":lo12:own_table")
        table = [0, 4, 4, 4, 8, 8, 8, 16, 16, 16, 32, 32, 32, 64, 64, 65]

        def library(name, part, values=table):
            kind = [f".type {each}, %{sort}" for each, sort in (("pick", "function"), ("fixed", "function"), ("own_table", "object"))] * (not mac)
            text = [".text", f".globl {sign}pick", f".globl {sign}fixed", *kind, ".p2align 4", f"{sign}pick:"]
            text += [f"  adrp x8, {far}", f"  add x8, x8, {low}", "  ldrb w0, [x8, x0]", "  ret", *[".size pick, .-pick"] * (not mac)]
            text += [f"{sign}fixed:", f"  adrp x8, {far}", f"  add x8, x8, {low}", "  ldrh w0, [x8, #14]", "  ret", *[".size fixed, .-fixed"] * (not mac)]
            text += [part, ".p2align 3", "own_table:", f"  .byte {', '.join(map(str, values))}", *[".size own_table, 16"] * (not mac)]
            (self.work / f"{name}.s").write_text("\n".join(text) + "\n")
            subprocess.run(["cc", "-c", f"{name}.s", "-o", f"{name}.o"], cwd=self.work, check=True)
            subprocess.run(["cc", "-shared", "-nostdlib", *["-lSystem"] * mac, "-o", f"{name}.so", f"{name}.o"], cwd=self.work, check=True)

        quiet = ".section __TEXT,__const" if mac else ".section .rodata"
        library("good", quiet)
        changed = [*table[:-1], 64]
        library("wrong", quiet, changed)
        library("open", ".section __DATA_CONST,__const" if mac else ".data")
        wrong = self.work / "wrong.so"
        for name, unit, value in (("pick", 1, bytes(changed)), ("fixed", 2, bytes(changed[-2:]))):
            with self.subTest(changed=name):
                code = objects.code(wrong, name)
                self.assertEqual(code, objects.code(self.work / "good.so", name))
                _, found = objects.beside(wrong, name, code, {"T": bytes(table)})
                self.assertEqual([row[1:] for row in found], [("beside_0", unit, value)])
        page = f"const T: [u8; 16] = {table};\nfn pick(i: usize) -> u8 requires i < 16 ensures result == T[i];\n"
        (self.work / "pick.peli").write_text(page)
        (self.work / "fixed.peli").write_text("fn fixed() -> usize ensures result == 16704;\n")
        for name in ("pick", "fixed"):
            with self.subTest(name=name):
                self.assertIn("The code uses constants outside of itself: ", self.pel("check", f"{name}.peli", "--code", "good.so", "--out", name))
                self.assertIn("The code uses constants outside of itself: ", self.pel("verify", name, f"{name}.peli", "--program", "good.so"))
        said = json.loads(self.pel("verify", "pick", "pick.peli", "--program", "good.so", "--json"))
        self.assertEqual([(each["name"], each["bytes"]) for each in said["constants"]], [("T", bytes(table).hex())])
        for more, status, words in (
            ((), 2, "so the claim holds only in a file that has them: give it with --program"),
            (("--program", "good.o"), 1, "good.o "),
            (("--program", "wrong.so"), 1, "in wrong.so the constant 'T' of the proved code has another place or other bytes than in the claim"),
        ):
            with self.subTest(words=words):
                self.assertIn(words, self.pel("verify", "pick", "pick.peli", *more, status=status))
        self.assertIn("reads only its own code with its tables and the constants named below", self.pel("verify", "pick", "pick.peli", "--program", "good.so"))
        if mac:
            (self.work / "other.c").write_text("int other(void) { return 1; }\n")
            subprocess.run(["cc", "-arch", "x86_64", "-shared", "-o", "other.so", "other.c"], cwd=self.work, check=True)
            for name, status in (("good", 0), ("wrong", 1)):
                subprocess.run(["lipo", "-create", f"{name}.so", "other.so", "-output", f"{name}-both.so"], cwd=self.work, check=True)
                self.assertNotIn("Traceback", self.pel("verify", "pick", "pick.peli", "--program", f"{name}-both.so", status=status))
            twice = (self.work / "good-both.so").read_bytes()
            other = twice.replace(bytes.fromhex("01000007"), bytes.fromhex("0100000c"), 1)
            (self.work / "twice.so").write_bytes(other)
            self.assertIn("has several parts for ARM64", self.pel("verify", "pick", "pick.peli", "--program", "twice.so", status=1))
        for name, data, words in (("text", b"no program", "is no program or library"), ("short", (self.work / "good.so").read_bytes()[:40], "")):
            (self.work / name).write_bytes(data)
            self.assertIn(words, self.pel("verify", "pick", "pick.peli", "--program", name, status=1))
        for tag, value in ((22, 0), (30, 4)):
            linked = objects.ELF.ljust(16, b"\0") + struct.pack("<HHIQQQIHHHHHH", 3, 183, 1, 0, 64, 0, 0, 64, 56, 1, 64, 0, 0)
            linked += struct.pack("<IIQQQQQQ", 2, 4, 120, 120, 120, 32, 32, 8) + struct.pack("<QQQQ", tag, value, 0, 0)
            with self.assertRaisesRegex(objects.Unread, "DT_TEXTREL"):
                objects.areas(linked)
        (self.work / "less.peli").write_text(page.replace("64, 65", "64, 64"))
        self.pel("verify", "pick", "less.peli", "--program", "good.so", status=1)
        for own, status, words in (("wrong.so", 1, "pick: not proved"), ("open.so", 2, "in a part of the file that can be written"), ("good.o", 2, "If it is a constant, link the file")):
            with self.subTest(library=own):
                self.assertIn(words, self.pel("check", "pick.peli", "--code", own, status=status))
        known = self.work / "pick" / "beside.json"
        kept = known.read_text()
        saved = json.loads(kept)
        place, own, value = saved["constants"][0]
        for change in ({"page": 5}, {"page": None if saved["page"] is not None else 5}, {"constants": [[place + 4, own, value]]}, {"constants": [[place, own, value[:-1] + "0"]]}, {"constants": []}):
            with self.subTest(change=change):
                known.write_text(json.dumps(saved | change))
                self.pel("verify", "pick", "pick.peli", "--program", "good.so", status=1 if (saved | change)["constants"] else 2)
        known.unlink()
        self.pel("verify", "pick", "pick.peli", "--program", "good.so", status=1)
        known.write_text(kept)
        self.pel("verify", "pick", "pick.peli", "--program", "good.so")
        (self.work / "said.peli").write_text(page.replace("requires", 'beside at 64 T b"abc" requires'))
        self.assertIn("is written by the tool from a linked file, leave it out", self.pel("check", "said.peli", "--code", "good.so", status=2))

    def test_slices_that_may_be_the_same_memory(self):
        codes = {
            "copy": "b9400028 b9000008 b9400428 b9000408 d65f03c0",
            "turn": "29402428 29002009 d65f03c0",
            "same": "eb01001f 54000060 29402428 29002408 d65f03c0",
            "miss": "eb01001f 54000061 29402428 29002408 d65f03c0",
            "late": "b9400428 b9000008 b9400028 b9000408 d65f03c0",
            "add": "b9400028 b9400049 0b080128 b9000008 b9400428 b9400449 0b080128 b9000408 d65f03c0",
            "twice": "b9400028 b9000008 b9400049 0b080128 b9000008 b9400428 b9000408 b9400449 0b080128 b9000408 d65f03c0",
        }
        sign = "_" if sys.platform == "darwin" else ""
        lines = [".text"]
        for name, words in codes.items():
            lines += [f".globl {sign}{name}", ".p2align 4"]
            lines += [f".type {name}, %function"] * (not sign) + [f"{sign}{name}:"]
            lines += [f"  .inst 0x{word}" for word in words.split()]
            lines += [f".size {name}, .-{name}"] * (not sign)
        (self.work / "two.s").write_text("\n".join(lines) + "\n")
        subprocess.run(["cc", "-c", "two.s", "-o", "two.o"], cwd=self.work, check=True)
        pair, both = "h: &mut [u32; 2], g: &[u32; 2]", "h: &mut [u32; 2], f: &[u32; 2], g: &[u32; 2]"
        straight = "ensures h[0] == old(g[0]), h[1] == old(g[1])"
        crossed = "ensures h[0] == old(g[1]), h[1] == old(g[0])"
        summed = "ensures forall i in 0..2: h[i] == (old(f[i]) + old(g[i])) & 4294967295"
        word = "same or apart h, g"

        def page(name, slices, said, rest):
            file = self.work / f"{name}{'-same' * bool(said)}.peli"
            file.write_text(f"fn {name}({slices}) -> usize {said} {rest};\n")
            return file.name

        for name, slices, said, rest in (
            ("copy", pair, word, straight),
            ("turn", pair, word, crossed),
            ("same", pair, word, straight),
            ("add", both, f"same or apart h, f {word}", summed),
            ("add", both, word, summed),
        ):
            with self.subTest(right=name, said=said):
                told = self.pel("check", page(name, slices, said, rest), "--code", "two.o")
                self.assertIn("h and g are the same memory or do not overlap", told)
        self.assertIn("miss: not proved\n  line 1: cannot prove postcondition", self.pel("check", page("miss", pair, word, straight), "--code", "two.o", status=1))
        for name, slices, rest in (("late", pair, crossed), ("twice", both, summed)):
            with self.subTest(wrong=name):
                told = self.pel("check", page(name, slices, word, rest), "--code", "two.o", status=1)
                self.assertRegex(told, f"{name}: not proved\n  line 1: cannot prove postcondition .*old\\(g.*\n    known:\n(      .*\n)*      h and g are the same memory\n")
                told = self.pel("check", page(name, slices, "", rest), "--code", "two.o")
                self.assertIn(f"note: the contract of '{name}' asks that h and g do not overlap", told)
        texts = [page("copy", pair, said, straight) for said in ("", word)]
        for k, own in enumerate(texts):
            self.pel("check", own, "--code", "two.o", "--out", f"bundle-{k}")
            self.pel("verify", f"bundle-{k}", own)
            self.pel("verify", f"bundle-{k}", texts[1 - k], status=1)
        (self.work / "own.pel").write_text(f"pub fn copy({pair}) -> usize {word} {straight} {{ let a = g[0]; h[1] = g[1]; h[0] = a; return 0; }}\n")
        self.assertIn("is for code of another compiler", self.pel("check", "own.pel", status=2))
        wide = "h: &mut [u32; 2], g: &[u32; 3]"
        loose = "h: &mut [u32], g: &[u32]"
        for slices, said, rest, words in (
            (pair, word, "ensures h[0] == g[0]", "say which value is meant"),
            (pair, word, "ensures forall i in 0..2: h[i] == old(h[i]) || h[i] == g[i]", "say which value is meant"),
            (pair, word, "ensures h[g[0] & 1] >= 0", "say which value is meant"),
            (pair, word, "requires h[0] != g[0] " + straight, "when 'h' and 'g' are the same memory"),
            (pair, "same or apart h, h", straight, "one slice that is written and one that is only read"),
            (pair, "same or apart h, k", straight, "'k' is none"),
            (pair, f"{word} {word}", straight, "names each slice that is read once"),
            (both.replace("f: &[", "f: &mut ["), "same or apart h, f", straight, "one slice that is written and one that is only read"),
            (wide, word, straight, "needs the same length in both types"),
            (loose, word, "requires h.len() == 2, g.len() == 2 " + straight, "needs the same length in both types"),
            ("h: &mut [u32; 2], g: &[u8; 2]", word, straight, "elements of different types"),
        ):
            with self.subTest(said=said, rest=rest):
                status = 1 if words.startswith("when") else 2
                self.assertIn(words, self.pel("check", page("copy", slices, said, rest), "--code", "two.o", status=status))

    def test_a_place_as_a_number(self):
        head = "struct Span { begin: u64, end: u64 }\n"
        codes = {
            "sum": "add x0, x0, x1\nret",
            "at": "add x0, x0, x2\nret",
            "late": "add x0, x0, x2\nadd x0, x0, #1\nret",
            "span": "add x8, x1, x2\nstp x1, x8, [x0]\nret",
            "turn": "add x8, x1, x2\nstp x8, x1, [x0]\nret",
            "find": "ldrb w8, [x0]\ncmp w8, #0\ncsel x0, x0, xzr, ne\nret",
            "lose": "ldrb w8, [x0]\ncmp w8, #0\ncsel x0, xzr, x0, ne\nret",
        }
        sign = "_" if sys.platform == "darwin" else ""
        lines = [".text"]
        for name, body in codes.items():
            lines += [f".globl {sign}{name}", ".p2align 2", *[f".type {name}, %function"] * (not sign), f"{sign}{name}:", body, *[f".size {name}, .-{name}"] * (not sign)]
        (self.work / "places.s").write_text("\n".join(lines) + "\n")
        self.link_program("places")
        place = "(s: &mut [u8], i: usize) -> u64 requires i <= s.len() ensures result == address(s) + i;\n"
        both = "(p: &mut [Span; 1], s: &[u8]) -> usize ensures p[0].begin == address(s), p[0].end == address(s) + s.len();\n"
        some = "(s: &[u8; 4]) -> u64 ensures s[0] != 0 ==> result == address(s), s[0] == 0 ==> result == 0;\n"

        def tried(name, rest, status=0):
            (self.work / "places.peli").write_text(f"{head}fn {name}{rest}")
            return self.pel("check", "places.peli", "--code", "places.o", *["--out", name] * (status == 0), status=status)

        for name, rest in (("sum", "(x: u64, y: u64) -> u64 requires x + y < 1000 ensures result == x + y;\n"), ("at", place), ("span", both), ("find", some)):
            with self.subTest(right=name):
                self.assertIn(f"{name}: proved", tried(name, rest))
                done = self.pel("verify", name, "places.peli", "--program", "app")
                self.assertIn(f"the function '{name}' in app is exactly this code", done)
        for name, rest in (("late", place), ("turn", both), ("lose", some), ("at", place.replace("requires i <= s.len() ", ""))):
            with self.subTest(wrong=name):
                self.assertRegex(tried(name, rest, 1), r"line 2: cannot prove postcondition .*address\(s\)")
        for name, rest, words in (
            ("at", place.replace("requires i", "requires address(s) == i, i"), "'address(..)' is for 'ensures'"),
            ("at", place.replace("address(s)", "address(i)"), "names a slice, and 'i' is none"),
            ("at", place.replace("address(s)", "address(q)"), "names a slice, and 'q' is none"),
            ("span", both.replace("p[0].begin ==", "address(p) < address(s), p[0].begin =="), "can only be equal or not"),
            ("sum", "(p: &[u8; 1], s: &[u8; 1]) -> bool ensures result == (address(p) < address(s));\n", "can only be equal or not"),
        ):
            with self.subTest(words=words):
                self.assertIn(words, tried(name, rest, 2))
        (self.work / "own.pel").write_text("pub fn own(s: &[u8; 4]) -> u64 ensures result != address(s) { return 0; }\n")
        self.assertIn("is for code of another compiler", self.pel("check", "own.pel", status=2))

    def test_a_length_named_in_the_type(self):
        source = """pub fn blend(n: usize, to: &mut [u16; n], from: &[u8; n], key: &[u8; 2], rest: &[u8]) -> usize
    requires n > 0
    ensures result == n, to[0] == from[0] + key[1], forall i in 1..n: to[i] == old(to[i])
{
    to[0] = from[0] + key[1];
    return n;
}

pub fn clear(to: &mut [u8; n], n: usize) -> usize
    ensures forall i in 0..n: to[i] == 0
{
    for i in 0..n
        invariant forall j in 0..i: to[j] == 0
    {
        to[i] = 0;
    }
    return 0;
}
"""
        (self.work / "named.pel").write_text(source)
        for name in ("blend", "clear"):
            self.pel("build", "--library", "named.pel", name)
        text = (self.work / "blend.h").read_text()
        self.assertIn("size_t blend(size_t n, uint16_t *to, const uint8_t *from, const uint8_t key[2], const uint8_t *rest, size_t rest_len);", text)
        self.assertIn("to and from are only pointers: n says how many elements are behind each.", text)
        self.assertIn("key is a pointer to 2 elements; no argument holds the number.", text)
        text = (self.work / "clear.h").read_text()
        self.assertIn("to is only a pointer: n says how many elements are behind it.", text)
        self.assertNotIn("the number of elements behind it", text)
        main = r"""#include <stdio.h>
#include "blend.h"
#include "clear.h"
int main(void) {
    uint16_t to[3] = {9, 8, 7};
    uint8_t from[3] = {250, 1, 2}, key[2] = {3, 10};
    if (blend(3, to, from, key, from, 0) != 3 || to[0] != 260 || to[1] != 8 || to[2] != 7) return 1;
    clear(from, 2);
    if (from[0] || from[1] || from[2] != 2) return 2;
    puts("right");
}
"""
        (self.work / "named.c").write_text(main)
        subprocess.run(["cc", "-Wall", "-Werror", "named.c", "blend.o", "clear.o", "-o", "named"], cwd=self.work, check=True)
        self.assertEqual(subprocess.run([self.work / "named"], capture_output=True, text=True, check=True).stdout, "right\n")
        done = self.pel("check", "named.pel", "clear", "--write-contract", "clear.peli", "--out", "clear")
        self.assertIn("to is only a pointer: n says how many elements are behind it.", done)
        self.assertNotIn("what to[", done)
        self.pel("verify", "clear", "clear.peli")
        page = (self.work / "clear.peli").read_text()
        for name, old, new in (("fixed", "; n]", "; 4]"), ("loose", "; n]", "]"), ("turned", "to: &mut [u8; n], n: usize", "n: usize, to: &mut [u8; n]")):
            with self.subTest(page=name):
                self.assertIn(old, page)
                (self.work / f"{name}.peli").write_text(page.replace(old, new))
                self.pel("verify", "clear", f"{name}.peli", status=1)
        loose = source[source.index("pub fn clear") :].replace("; n]", "]").replace("    ensures", "    requires to.len() == n\n    ensures")
        (self.work / "loose.pel").write_text(loose)
        self.pel("check", "loose.pel", "clear", "--write-contract", "own.peli", "--out", "loose")
        self.pel("verify", "loose", "own.peli")
        self.pel("verify", "loose", "clear.peli", status=1)
        (self.work / "sizes.pel").write_text("const n: usize = 4;\n\npub fn four() -> usize ensures result == n { return n; }\n")
        (self.work / "taken.pel").write_text("use sizes: n;\n" + source)
        self.pel("check", "taken.pel", "clear", "--write-contract", "taken.peli")
        self.assertEqual((self.work / "taken.peli").read_text(), page)
        (self.work / "taken.pel").write_text("use sizes: n;\n" + source.replace("to: &mut [u8; n], n: usize", "to: &mut [u8; n]"))
        self.assertIn("They may be read, for &mut also written. No register holds the number.", self.pel("check", "taken.pel", "clear"))

    def test_a_length_in_the_type(self):
        source = """const KEY: usize = 32;

struct Pair { low: u64, tag: u8 }

pub fn last(key: &[u8; KEY], n: u8, on: bool) -> usize
    ensures on == true ==> result == key[31] + n, on == false ==> result == 0
{
    if on { return key[31] + n; }
    return 0;
}

pub fn add(h: &mut [u32; 10], f: &[u32; 10], n: usize) -> usize
    requires n <= 10
    ensures result == n, forall i in 0..n: h[i] == f[i], forall i in n..10: h[i] == old(h[i])
{
    for i in 0..n
        invariant forall j in 0..i: h[j] == f[j], forall j in i..10: h[j] == old(h[j])
    {
        h[i] = f[i];
    }
    return n;
}

pub fn mark(p: &mut [Pair; 2], tag: u8) -> usize
    ensures result == p[1].low, p[1].tag == tag, p[0].low == old(p[0].low)
{
    p[1].tag = tag;
    return p[1].low;
}
"""
        (self.work / "known.pel").write_text(source)
        heads = {
            "last": "size_t last(const uint8_t key[32], uint8_t n, bool on);",
            "add": "size_t add(uint32_t h[10], const uint32_t f[10], size_t n);",
            "mark": "size_t mark(struct Pair p[2], uint8_t tag);",
        }
        for name, head in heads.items():
            self.pel("build", "--library", "known.pel", name)
            text = (self.work / f"{name}.h").read_text()
            self.assertIn(head, text)
            self.assertIn("no argument holds the number", text)
            self.assertNotIn("the number of elements behind it", text)
        main = r"""#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "add.h"
#include "last.h"
#include "mark.h"
int main(void) {
    size_t page = sysconf(_SC_PAGESIZE);
    uint8_t *room = mmap(0, 4 * page, PROT_NONE, MAP_PRIVATE | MAP_ANON, -1, 0);
    if (room == MAP_FAILED || mprotect(room, page, PROT_READ | PROT_WRITE) || mprotect(room + 2 * page, page, PROT_READ | PROT_WRITE)) return 2;
    uint8_t *key = room + page - 32;
    key[31] = 200;
    if (last(key, 100, true) != 300 || last(key, 100, false) != 0) return 3;
    uint32_t *h = (uint32_t *)(room + page) - 10, *f = (uint32_t *)(room + 3 * page) - 10;
    for (int i = 0; i < 10; i++) f[i] = i + 5, h[i] = 77;
    if (add(h, f, 9) != 9 || h[0] != 5 || h[8] != 13 || h[9] != 77 || add(h, f, 10) != 10 || h[9] != 14) return 4;
    struct Pair *p = (struct Pair *)(room + page) - 2;
    memset(p, 0, 32);
    p[1].low = 9;
    if (sizeof *p != 16 || mark(p, 6) != 9 || p[1].tag != 6) return 5;
    puts("right");
}
"""
        (self.work / "known.c").write_text(main)
        subprocess.run(["cc", "-Wall", "-Werror", "known.c", "add.o", "last.o", "mark.o", "-o", "known"], cwd=self.work, check=True)
        self.assertEqual(subprocess.run([self.work / "known"], capture_output=True, text=True, check=True).stdout, "right\n")
        done = self.pel("check", "known.pel", "last", "--write-contract", "last.peli", "--out", "last")
        self.assertIn("A slice is valid if the caller gives a pointer to as many elements as its type says.", done)
        self.pel("verify", "last", "last.peli")
        page = (self.work / "last.peli").read_text()
        others = {
            "more": page.replace("= 32", "= 33"),
            "less": page.replace("= 32", "= 31").replace("key[31]", "key[30]"),
            "loose": page.replace("&[u8; KEY]", "&[u8]").replace("    ensures", "    requires key.len() == 32\n    ensures"),
            "turned": page.replace("key: &[u8; KEY], n: u8, on: bool", "n: u8, key: &[u8; KEY], on: bool"),
        }
        for name, text in others.items():
            with self.subTest(page=name):
                self.assertNotEqual(text, page)
                (self.work / f"{name}.peli").write_text(text)
                self.pel("verify", "last", f"{name}.peli", status=1)

    def test_no_clause_is_lost(self):
        """Every contract of the examples and tests is printed whole, by an independent count."""
        files = [*(p for kind in ("*.pel", "*.peli") for p in CORE.rglob(kind)), *(CORE / "tests").glob("*.py")]
        texts = []
        for path in files:
            if path.suffix != ".py":
                text = path.read_text()
                folds = {"numeral": "parse_index/numeral.pel", "word": "read_be32/word.pel"}
                missing = [file for name, file in folds.items() if path.parent.parent == EXAMPLES and re.search(rf"\b{name}\(", text) and "fold " not in text]
                text = "".join((EXAMPLES / file).read_text() for file in missing) + text
                texts.append((path.name, text, path))
                continue
            for node in ast.walk(ast.parse(path.read_text())):
                if isinstance(node, ast.Constant) and isinstance(node.value, (str, bytes)):
                    text = node.value if isinstance(node.value, str) else node.value.decode("utf-8", "replace")
                    if re.match(r"\s*(pub |inline )?(fn|const|struct|enum|spec|lemma|fold|layout) \w+", text):
                        texts.append((f"{path.name}:{node.lineno}", text, None))

        def flat(text):
            return re.sub(r"\s", "", text)

        def frames(head, changes):
            areas = {}
            for part in changes:
                name, span = "".join(part[:-1]).split("[")
                areas.setdefault(name, []).append(span.partition(".."))
            index = "i"
            while (index, ":") in zip(head, head[1:]):
                index += "_"
            for name, spans in areas.items():
                length = f"{name}.len()"
                same = f"{name}[{index}] == old({name}[{index}])"
                if len(spans) == 1 and not spans[0][1]:
                    at = spans[0][0]
                    yield f"{at} < {length}"
                    yield f"forall {index} in 0..{length}: {index} != {at} ==> {same}"
                    continue
                start = "0"
                for i, (lo, _, hi) in enumerate(spans):
                    if i:
                        yield f"{start} <= {lo}"
                    yield f"forall {index} in {start}..{lo}: {same}"
                    if hi:
                        yield f"{lo} <= {hi}"
                    start = hi or f"{lo} + 1"
                yield f"{start} <= {length}"
                yield f"forall {index} in {start}..{length}: {same}"

        words, count = {"requires", "ensures", "releases", "decreases", "example"}, 0

        def read(row):
            place, text, path = row
            whole = path is not None and "fn " in text and not re.search(r"^relation ", text, re.M)
            written = None
            if path and pel.application.main_source(text.encode()):
                written = {name for name, head in self.heads(text) if (words | {"changes", "same", "macos"}).intersection(head)}
                if not written:
                    return place, text, whole, {}, "", {}
                used = {}
                for name in verify.module_names(text.encode()):
                    local = path.with_name(name + ".pel")
                    used[name] = (local if local.exists() else ROOT / "lib" / local.name).read_text()
            else:
                used = self.named(path) if path else {}
            try:
                contracts = functions(text, *used.values(), private=True)
                if written is not None:
                    contracts = {name: contracts[name] for name in written}
            except Unsaid as e:
                return place, text, whole, {}, str(e), used
            return place, text, whole, contracts, "".join(each.problem for each in contracts.values()), used

        with ThreadPoolExecutor(os.cpu_count()) as pool:
            rows = list(pool.map(read, texts))
        for place, text, whole, contracts, wrong, used in rows:
            ending = re.compile(rf"(?<=\w)_in_(?:{'|'.join([*used, '@'])})\b")
            with self.subTest(place=place):
                self.assertFalse(whole and wrong, wrong)
            for name, head in self.heads(text):
                each = contracts.get(name)
                if not each:
                    continue
                with self.subTest(place=place, name=name):
                    if each.problem:
                        self.assertRaises(Unsaid, each.told)
                        self.assertRaises(Unsaid, each.page)
                        self.assertRaises(Unsaid, each.header)
                        continue
                    count += 1
                    told = ending.sub("", each.told(everything=True))
                    parts, changes, depth, before = [], [], 0, ""
                    current = parts
                    names_in_clauses = set()
                    for index, mark in enumerate(head):
                        depth -= mark in (")", "]", "}")
                        if not depth and head[index : index + 3] == ["same", "or", "apart"]:
                            names_in_clauses.update(range(index, index + 3))
                            current = parts
                            current.append([])
                            before = mark
                            continue
                        last = current[-1] if current else []
                        among = "forall" in last and ":" not in last[last.index("forall") :]
                        clause = mark in words and re.match(r"[\w)\]},'\"]", before[-1:] or "=") and before not in ("in", "if", "forall")
                        between_slices = len(last) == 3 and last[:2] == ["or", "apart"]
                        if depth == 0 and mark == "changes" and index + 2 < len(head) and head[index + 2] in ("[", "."):
                            current = changes
                            current.append([])
                            names_in_clauses.add(index)
                        elif depth == 0 and clause:
                            current = parts
                            current.append([])
                        elif depth == 0 and mark == "," and current and not among and not between_slices:
                            current.append([])
                        elif current:
                            current[-1].append(mark)
                        depth += mark in ("(", "[", "{")
                        before = mark
                    said = [ending.sub("", text) for texts in each.clauses.values() for text in texts]
                    expected = ["".join(part) for part in parts if part]
                    if changes:
                        expected.extend(frames(head, changes))
                    self.assertEqual(sorted(map(flat, expected)), sorted(map(flat, said)))
                    for text_of in said:
                        if text_of in each.clauses["same"]:
                            pair = re.fullmatch(r"or\s+apart\s+(\w+)\s*,\s*(\w+)", text_of)
                            self.assertIsNotNone(pair, text_of)
                            self.assertIn(f"{pair[1]} and {pair[2]} are the same memory or do not overlap", told)
                            continue
                        for piece in text_of.split("==>") if text_of in [ending.sub("", text) for text in each.releases] else [text_of]:
                            self.assertIn(flat(piece), flat(told))
                    names = {
                        mark for i, mark in enumerate(head)
                        if i not in names_in_clauses and re.fullmatch(r"[A-Za-z_]\w*", mark)
                        and (i == 0 or head[i - 1] != "with")
                    }
                    names -= words | {"with", "cleared"}
                    self.assertLessEqual(names, set(re.findall(r"\w+", told)))
        self.assertGreater(count, 3000)

    def test_a_contract_is_printed_whole_or_not_at_all(self):
        pair = "struct Pair { a: usize, b: bool }\n"
        head = "pub fn f(s: &[u8], stack: usize, t: Pair, ghost p: usize) -> usize\n"
        body = "{ return stack; }\n"
        clauses = [
            "t == Pair { a: stack, b: true }",
            "s[0] == b'{'",
            "s[1] == b','",
            's.matches_at(2, b"//  }")',
            "if stack < 2 { stack < s.len() } else { true }",
            "stack < s.len()",
        ]
        contract = functions(pair + head + "    requires " + ", // {\n  ".join(clauses) + ",\n    ensures result == stack, p == stack ==> result == p\n" + body)["f"]
        self.assertEqual((contract.requires, contract.ensures), (clauses, ["result == stack", "p == stack ==> result == p"]))
        told = contract.told()
        for text in (*clauses, "ghost p: usize", "struct Pair", "with valid slices and values", "for any p"):
            self.assertIn(text, told)
        for text in (contract.page(), contract.header()):
            self.assertTrue(all(clause in text for clause in clauses[:3]))
        self.assertNotIn("size_t p", contract.header())
        fold = "".join((EXAMPLES / "read_be32" / name).read_text() for name in ("word.pel", "main.pel"))
        self.assertIn("next == value * 256 + byte", next(iter(functions(fold).values())).told())
        for wrong in ("requires s.len() > 1 { true }", "requires stack < 3 ensures result == 1 requires stack < 2", "requires , stack < 2", "requires stack < (2"):
            with self.subTest(wrong=wrong):
                with self.assertRaisesRegex(Unsaid, r"^line \d+: "):
                    functions(pair + head + "    " + wrong + "\n" + body)["f"].told()
        wide = "fn f(s: &[u8], n: usize) -> usize requires n < 9, s.len() == 2 * n ensures forall r in 0..2, j in 0..n: s[r * n + j] < 10, result == n { return n; }"
        grid = "pub fn f(out: &mut [u8], n: usize) -> usize requires n <= out.len() ensures result == n, forall i in 0..n, c in 0..4: out[i] == c - c { return n; }"
        self.assertIn("what out[n..out.len()] holds afterwards", functions(grid)["f"].silent()[0])
        self.assertEqual(functions(wide)["f"].problem, "")
        self.assertEqual(functions(wide)["f"].ensures, ["forall r in 0..2, j in 0..n: s[r * n + j] < 10", "result == n"])
        limits = "const LIMIT: usize = 9;\nspec fn cap(x: usize) -> usize { x + LIMIT }\n"
        two = "use limits;\nconst LIMIT: usize = 5;\npub fn f(x: usize) -> usize requires x < 100%s ensures result == cap(x) { return x + 9; }\n"
        (self.work / "limits.pel").write_text(limits)
        for more, words in (("", ["const LIMIT_in_limits: usize = 9;  // limits.pel", "x + LIMIT_in_limits"]), (", x < 90 + LIMIT", ["const LIMIT: usize = 5;\n", "const LIMIT_in_limits: usize = 9;  // limits.pel", "x + LIMIT_in_limits"])):
            with self.subTest(more=more):
                (self.work / "two.pel").write_text(two % more)
                bundle = f"two{len(more)}.proof"
                told = self.pel("check", "two.pel", "--out", bundle)
                for text in (told, self.pel("verify", bundle, "two.pel"), functions(two % more, limits)["f"].header()):
                    self.assertTrue(all(word in text for word in words), text)
                    self.assertEqual(text.count("const LIMIT"), len(more) // 15 + 1)
        lost = "pub fn f(s: &[u8], t: Pair, i: usize) -> usize\n    requires t == Pair { a: i, b: true }, i < s.len()\n    ensures result == s[i]\n{ return s[i]; }\n"
        (self.work / "lost.pel").write_text(pair + lost)
        told = self.pel("check", "lost.pel", "--out", "lost.proof")
        self.assertIn("    i < s.len()\n", told)
        self.assertIn("result == s[i]\n", told)
        self.assertIn("    i < s.len()\n", self.pel("verify", "lost.proof", "lost.pel"))


if __name__ == "__main__":
    switches.begin(BIN, verify.shared_cache())
    unittest.main()
