import json
import os
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import component
from verify import Rejected, Session, digest

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "examples/packet"
PEL = ROOT / "bin/pel"


class Components(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.page = self.root / "load16.peli"
        self.source = self.root / "load16.pel"
        for path in [self.page, self.source]:
            shutil.copyfile(SOURCE / path.name, path)
        self.obj = self.root / "value.o"
        self.proof = self.root / "proof"
        self.exe = self.root / "caller"

    def pel(self, *args, status=0):
        env = dict(os.environ, PEL_CACHE="0", PEL_MODEL="0")
        p = subprocess.run([PEL, *args], cwd=self.root, capture_output=True, env=env, text=True, timeout=180)
        self.assertEqual(p.returncode, status, (args, p.stdout[-700:], p.stderr[-700:]))
        return p.stdout

    def build(self, *extra):
        self.pel("build", self.source, "--contract", self.page, "--library", "-o", self.obj, *extra)

    def replay(self, *extra, status=0):
        out = self.pel("verify", self.proof, self.page, "--object", self.obj, "--json", *extra, status=status)
        result = json.loads(out)
        self.assertEqual(result["accepted"], status == 0)
        return result

    def linked(self, obj):
        driver = self.root / "driver.c"
        driver.write_text("""#include "value.h"
int main(void) {
    uint8_t data[] = {11, 0x34, 0x12, 19};
    return load16(data, 4, 1) != 0x1234;
}
""")
        subprocess.run(["cc", "-O2", "-Wall", "-Werror", driver, obj, "-o", self.exe], check=True)

    def independently(self, image):
        submit = ROOT / "core/offer.py"
        accept = ROOT / "target/release/pel-accept"
        package = self.root / "package"
        profile = self.root / "profile"
        expanded = self.root / "octets.peli"
        expanded.write_text(self.page.read_text().replace("data[i: le u16]", "(data[i] | data[i + 1] << 8)"))
        self.assertNotEqual(self.page.read_bytes(), expanded.read_bytes())

        def run(*command, ok=True):
            proc = subprocess.run(command, capture_output=True, text=True, timeout=90)
            self.assertEqual(proc.returncode == 0, ok, proc.stderr[-500:])
            return proc.stdout

        run(sys.executable, "-IB", submit, "claim", expanded, profile)
        approved = json.loads(run(accept, "--identify", profile))
        self.assertFalse(approved["Accepted"])
        run(sys.executable, "-IB", submit, "pack", self.proof, package, "--compact")
        self.assertEqual((package / "body.bin").read_bytes(), image)
        options = ["--still", "--verify", profile, approved["Claim"], package, "--linked", self.exe, "load16"]
        reply = json.loads(run(accept, *options))
        self.assertTrue(reply["Accepted"])
        self.assertEqual(reply["Claim"], approved["Claim"])
        self.assertEqual(reply["Image"], digest(image))
        self.assertEqual(reply["Linked"], digest(self.exe.read_bytes()))
        self.assertEqual(reply["Symbol"], "load16")
        self.assertGreater(reply["Steps"], approved["Steps"])
        verified = json.loads(self.pel("verify", package, expanded, "--program", self.exe, "--json"))
        self.assertEqual(verified["receipt"]["Linked"], reply["Linked"])
        self.assertEqual(verified["program"]["bytes"], len(image))
        self.assertEqual(verified["program"], dict(component.match(self.exe.read_bytes(), "load16", image), path=str(self.exe)))
        changed = self.root / "other"
        expanded.write_text(self.page.read_text().replace(": le u16]", ": be u16]"))
        run(sys.executable, "-IB", submit, "claim", expanded, changed)
        wrong = json.loads(run(accept, "--identify", changed))
        self.assertNotEqual(wrong["Claim"], approved["Claim"])
        run(accept, "--still", "--verify", changed, wrong["Claim"], package, "--image", self.proof / "body.bin", ok=False)
        (self.proof / "bridge.holproof").write_bytes(b"")
        try:
            leftover = self.root / "partial"
            run(sys.executable, "-IB", submit, "pack", self.proof, leftover, "--compact", ok=False)
            self.assertFalse(leftover.exists())
        finally:
            (self.proof / "bridge.holproof").unlink()

    def check_retained_proof(self, saved, program):
        data = saved.read_bytes()
        declared = self.page.read_bytes()
        executable = program.read_bytes()

        def copy(page, image, dest):
            page.name = "substitute"
            shutil.copytree(self.proof, dest)

        with Session(ROOT / "target/release", ROOT / "prover/theories", cache=None) as session:
            cache = component.LinkedProof(self.root / "retained")

            def verify(current=executable):
                answer, program = cache.check(session, declared, data, lambda: current, copy)
                self.assertEqual(program, current)
                return answer

            first = verify()
            self.assertFalse(first["proof_reused"])
            self.assertTrue(verify()["proof_reused"])
            with self.assertRaisesRegex(Rejected, "expected a contract"):
                cache.check(session, declared, data, lambda: executable, copy, symbol="different")
            for name in ("client.holproof", "candidate.holproof", "body.bin", "program"):
                with self.subTest(changed=name):
                    path = cache.bundle / name
                    raw = bytearray(path.read_bytes())
                    offset = first["program"]["at"] if name == "program" else len(raw) // 2
                    raw[offset] ^= 1
                    with self.assertRaises(Rejected):
                        if name == "program":
                            verify(bytes(raw))
                        else:
                            path.write_bytes(raw)
                            verify()
                    self.assertFalse(verify()["proof_reused"])

            watch = component.LinkedProof(self.root / "watch", watch=True)

            def select():
                return watch.check(session, declared, data, lambda: executable, copy,
                                   symbol="load16", path=program)[0]

            receiver = session.receiver
            with patch.object(receiver, "receive", wraps=receiver.receive) as sent:
                active = select()
                self.assertTrue(select()["receipt_reused"])
                self.assertEqual(sent.call_count, 1)
                request = sent.call_args.args[0]
            expected = active["receipt"]

            def replay(**changes):
                return receiver.request({**request, **changes})

            def check():
                result = replay()
                self.assertTrue(result["OK"] and result["Retained"], result)
                self.assertEqual(result["Replayed"], 0)
                self.assertEqual(result["Hits"], expected["Files"])
                for field in ("Model", "Image", "Symbol", "Linked", "Policy", "Client", "Steps"):
                    self.assertEqual(result[field], expected[field])

            check()
            for role in ("Reference", "Demands", "Source", "Candidate", "Delivery", "Policy", "Client"):
                with self.subTest(role=role):
                    altered = dict(request[role], SHA256="0" * 64)
                    result = replay(**{role: altered})
                    self.assertFalse(result["OK"] or result.get("Retained"))
            self.assertFalse(replay(Model=request["Model"][:-1])["OK"])
            self.assertFalse(replay(Pieces=[request["Candidate"]])["OK"])
            self.assertFalse(replay(Linked=dict(request["Linked"], Symbol="other"))["OK"])
            linked = self.root / "altered"
            changed = bytearray(executable)
            changed[active["program"]["at"]] ^= 1
            linked.write_bytes(changed)
            location = dict(request["Linked"], Path=str(linked))
            self.assertFalse(replay(Linked=location)["OK"])
            misplaced = replay(Linked=dict(location, SHA256=digest(changed)))
            self.assertTrue(misplaced["Retained"])
            self.assertFalse(misplaced["OK"])
            binary = Path(request["Image"]["Path"])
            body = binary.read_bytes()
            changed = bytes([body[0] ^ 1]) + body[1:]
            binary.write_bytes(changed)
            self.assertFalse(replay()["OK"])
            self.assertFalse(replay(Image=dict(request["Image"], SHA256=digest(changed)))["OK"])
            binary.write_bytes(body)
            check()
            with self.assertRaises(Rejected):
                watch.check(session, declared.replace(b"le u16", b"be u16"), data, lambda: executable, copy)
            self.assertFalse(select()["proof_reused"])
            stale = watch.prepare(session, declared, data, copy)
            latest = watch.prepare(session, declared, data, copy)
            with self.assertRaisesRegex(Rejected, "replaced"):
                stale(executable)
            with self.assertRaisesRegex(Rejected, "linked bytes differ"):
                latest(linked.read_bytes())
            with self.assertRaisesRegex(Rejected, "finished"):
                latest(executable)
            current = watch.prepare(session, declared, data, copy)
            final = current(executable)
            self.assertFalse(final["proof_reused"])
            self.assertEqual(final["receipt"]["Linked"], digest(executable))
            with self.assertRaisesRegex(Rejected, "finished"):
                current(executable)
            self.assertTrue(select()["receipt_reused"])

    def test_component_export(self):
        self.build("--assume-inputs")
        shutil.copyfile(SOURCE / "main.pel", self.root / "main.pel")
        self.source.write_text("impl load16 { return 0; }")
        run = ["check", self.root, "--component", "load16", "--link", self.page, self.obj,
               "--out", self.proof, "--json"]
        report = json.loads(self.pel(*run))
        self.assertEqual(report["program_status"], "open")
        checked = report["component"]
        self.assertTrue(checked["accepted"])
        self.assertFalse(checked["proof_reused"])
        saved = self.proof / "component.o"
        program = self.proof / "program"
        self.assertEqual(saved.read_bytes(), self.obj.read_bytes())
        self.assertEqual(checked["receipt"]["Linked"], digest(program.read_bytes()))
        replay = ["verify", self.proof, self.page, "--object", saved, "--program", program, "--json"]
        reply = json.loads(self.pel(*replay))
        self.assertTrue(reply["accepted"])
        self.assertEqual(reply["receipt"]["Image"], checked["receipt"]["Image"])
        self.assertEqual(reply["receipt"]["Linked"], checked["receipt"]["Linked"])
        self.pel(*run, status=2)
        self.check_retained_proof(saved, program)
        main = self.root / "main.pel"
        main.write_text(main.read_text().replace("fn main()", """seal {
    private extern fn unknown() -> error with io;
    fn call() -> error with io { unknown()?; return 0; }
}
fn main()""").replace("let packet =", "call()?; let packet ="))
        missing = self.root / "failed"
        rejected = json.loads(self.pel(*run[:-2], missing, "--json", status=1))
        self.assertFalse(missing.exists())
        self.assertEqual(rejected["component"], {"accepted": False, "reason": "link failed"})
        changed = bytearray(program.read_bytes())
        changed[checked["program"]["at"]] ^= 1
        program.write_bytes(changed)
        refused = json.loads(self.pel(*replay, status=1))
        self.assertNotIn("receipt", refused)
        self.assertIn("linked bytes differ", refused["reason"])
        self.assertNotIn("machine model", refused["reason"])

    @unittest.skipUnless(sys.platform == "darwin", "requires a macOS linker")
    def test_zero_alignment(self):
        code = ".text\n.globl _main\n_main:\nmov w0,#0\nret\n"
        for n in (4, 8, 16, 24, 56, 120):
            code += f""".p2align 6
.globl _aligned{n}
_aligned{n}:
mov w0,#0
ret
.space {n},0
.globl _next{n}
_next{n}:
ret
"""
        subprocess.run(["cc", "-arch", "arm64", "-x", "assembler", "-", "-o", self.exe], input=code, text=True, check=True)
        data = self.exe.read_bytes()
        at, extent = component.extract(data, "aligned8", True)
        image = extent[:8]
        for n in (8, 24, 56):
            placed = component.match(data, f"aligned{n}", image)
            self.assertEqual(placed["bytes"], len(image))
            self.assertEqual(placed["padding"], n)
        for n in (4, 16, 120):
            with self.assertRaises(Rejected):
                component.match(data, f"aligned{n}", image)
        for pos in (at, at + 8, at + 15):
            changed = bytearray(data)
            changed[pos] ^= 1
            with self.assertRaises(Rejected):
                component.match(bytes(changed), "aligned8", image)
        with self.assertRaises(Rejected):
            component.match(data, "aligned8", data[at : at + len(extent) + 4])
        with self.assertRaises(Rejected):
            component.match(data, "aligned8", image + bytes(2))

    def test_program_extent(self):
        self.build("--assume-inputs")
        self.pel("check", self.page, "--object", self.obj, "--out", self.proof)
        package = self.root / "package"
        subprocess.run([sys.executable, "-IB", ROOT / "core/offer.py", "pack", self.proof, package, "--compact"], check=True)
        image = (self.proof / "body.bin").read_bytes()
        self.assertGreater(len(image), 4)
        mach = sys.platform == "darwin"
        label = "_load16" if mach else "load16"
        following = "_after" if mach else "after"

        def link(first, second):
            asm = [".text", ".p2align 2", f".globl {label}"]
            if not mach:
                asm.append(f".type {label}, %function")
            asm += [f"{label}:", ".byte " + ",".join(map(str, first))]
            if not mach:
                asm.append(f".size {label}, .-{label}")
            asm += [f".globl {following}", f"{following}:", ".byte " + ",".join(map(str, second)), "ret"]
            obj = self.root / "extent.o"
            subprocess.run(["cc", "-x", "assembler", "-c", "-", "-o", obj], input="\n".join(asm) + "\n", text=True, check=True)
            self.linked(obj)
            subprocess.run([self.exe], check=True)

        def verify(bundle, status=0):
            return json.loads(self.pel("verify", bundle, self.page, "--program", self.exe, "--json", status=status))

        for first, second, reason in [(image[:4], image[4:], "extend beyond"), (image, image, "more than once")]:
            link(first, second)
            for bundle in (self.proof, package):
                refused = verify(bundle, 1)
                self.assertFalse(refused["accepted"])
                self.assertIn(reason, refused["reason"])
                self.assertNotIn("receipt", refused)
        for suffix in (image[-4:], bytes(64)):
            link(image + suffix, image[-4:])
            self.replay("--program", self.exe, status=1)
            for bundle in (self.proof, package):
                answer = verify(bundle)
                site = answer["program"]
                self.assertEqual(answer["program_status"], "open")
                self.assertEqual(site["coverage"], "prefix")
                self.assertEqual(site["name"], "load16")
                self.assertEqual(site["at"], self.exe.read_bytes().index(image))
                self.assertEqual(site["bytes"], len(image))
                self.assertEqual(site["behind"], len(suffix))
                self.assertEqual(site["padding"], 0)
                self.assertEqual(site["sha256"], digest(self.exe.read_bytes()))
                self.assertEqual(answer["receipt"]["Image"], digest(image))
                if mach:
                    self.assertEqual(site["placement"], "receiver")
                    self.assertEqual(answer["receipt"]["Linked"], site["sha256"])
                    self.assertEqual(answer["receipt"]["Symbol"], site["name"])
                else:
                    self.assertEqual(site["placement"], "local")
                    self.assertFalse(answer["receipt"].get("Linked"))
        text = self.pel("verify", package, self.page, "--program", self.exe)
        self.assertIn("begins with this code", text)
        self.assertIn("64 bytes behind it are not proved", text)
        self.assertNotIn("is exactly this code", text)
        if not mach:
            subprocess.run(["cc", "-shared", "-nostdlib", self.obj, "-o", self.exe], check=True)
            answer = verify(package)
            self.assertEqual(answer["receipt"]["Linked"], digest(self.exe.read_bytes()))
            self.assertNotIn("behind", answer["program"])

    def test_complete_named_machine_image(self):
        self.build("--assume-inputs")
        self.linked(self.obj)
        subprocess.run([self.exe], check=True)
        self.page.write_text("\n    " + self.page.read_text().replace("    requires", "          requires") + "\n")
        hint = self.pel("check", self.page, "--object", self.obj, "--out", self.proof)
        self.assertEqual(shlex.split(hint.split("check it with: ")[1].splitlines()[0]), ["pel", "verify", str(self.proof), str(self.page), "--object", str(self.obj)])
        self.assertIn("--program", hint)
        reply = self.replay("--program", self.exe)
        image = (self.proof / "body.bin").read_bytes()
        receipt = reply["receipt"]
        self.assertTrue(receipt["OK"])
        self.assertEqual(receipt["Interface"], digest(self.page.read_bytes()))
        self.assertEqual(receipt["Image"], digest(image))
        self.assertEqual(receipt["Linked"], digest(self.exe.read_bytes()))
        self.assertEqual(receipt["Symbol"], "load16")
        self.assertEqual(receipt["Replayed"], receipt["Steps"])
        self.assertEqual(receipt["Hits"], 0)
        self.assertEqual(receipt["Mode"], "received")
        self.assertIsNone(receipt["Input"])
        self.assertGreater(len(image), 0)
        for key, path in (("object", self.obj), ("program", self.exe)):
            start = reply[key]["at"]
            self.assertEqual(path.read_bytes()[start:start + len(image)], image)
            self.assertEqual(reply[key]["name"], "load16")
            self.assertEqual(reply[key]["bytes"], len(image))
            self.assertEqual(reply[key]["sha256"], digest(path.read_bytes()))
        self.independently(image)
        binary = self.root / "packet"
        parts = self.root / "parts"
        self.pel("build", SOURCE, "-o", binary, "--objects", parts)
        self.assertEqual(component.extract((parts / "load16.o").read_bytes(), "load16")[1], image)
        receipt = self.replay("--program", binary)["receipt"]
        self.assertEqual(receipt["Linked"], digest(binary.read_bytes()))
        self.replay("--program", self.obj, status=1)
        text = self.page.read_text()
        self.page.write_text(text.replace("result ==", "result !="))
        self.assertNotIn("receipt", self.replay(status=1))
        self.page.write_text(text)
        self.check_other_code(image)
        self.build()
        self.assertIn("entire object symbol", self.replay(status=1)["reason"])
        self.build("--assume-inputs")
        changed = self.proof / "client.holproof"
        changed.write_bytes(changed.read_bytes()[:17])
        self.obj = self.obj.rename(self.root / "selected object.o")
        temp = self.root / "temporary files"
        temp.mkdir()
        with patch.dict(os.environ, TMPDIR=str(temp)):
            refused = self.replay(status=1)
            verbose = self.replay("--verbose", status=1)
        for result in (refused, verbose):
            self.assertNotIn("receipt", result)
            reason = result["reason"]
            self.assertIn("damaged", reason)
            self.assertIn("different machine model", reason)
            self.assertEqual(shlex.split(reason.splitlines()[-1]),
                             ["pel", "check", str(self.page), "--object", str(self.obj), "--out", "NEW-PROOF"])
        self.assertNotIn("client.holproof: line", refused["reason"])
        self.assertIn("client.holproof: line", verbose["reason"])

    def check_other_code(self, image):
        suffix = self.root / "long.o"
        label = "_load16" if sys.platform == "darwin" else "load16"
        code = ",".join(map(str, image))
        source = f".text\n.globl {label}\n"
        if sys.platform != "darwin":
            source += f".type {label}, %function\n"
        source += f"{label}:\n.byte {code}\nret\n"
        if sys.platform != "darwin":
            source += f".size {label}, .-{label}\n"
        subprocess.run(["cc", "-x", "assembler", "-c", "-", "-o", suffix], input=source, text=True, check=True)
        self.linked(suffix)
        self.assertIn(image, self.exe.read_bytes())
        self.replay("--program", self.exe, status=1)
        original = self.obj.read_bytes()
        self.obj.write_bytes(suffix.read_bytes())
        self.assertIn("entire object symbol", self.replay(status=1)["reason"])
        self.obj.write_bytes(original)
        self.source.write_text("impl load16 { return 0; }\n")
        self.build("--assume-inputs")
        _, changed = component.extract(self.obj.read_bytes(), "load16")
        self.assertNotEqual(image, changed)
        self.replay(status=1)
        self.source.write_bytes((SOURCE / self.source.name).read_bytes())

    def test_condition_in_a_program(self):
        target = self.root / "sizes"
        shutil.copytree(ROOT / "examples/size_diff", target)
        entry = target / "main.pel"
        source = entry.read_text()
        post = source.split("    ensures ", 1)[1].split("\n{", 1)[0]
        entry.write_text(source.replace(post, "a > b && result == a - b || a <= b && result == b - a"))
        self.page.write_text("""fn difference(a: usize, b: usize) -> usize
    stack 0
    ensures a > b ==> result == a - b, a <= b ==> result == b - a;
""")
        report = json.loads(self.pel("check", target, "difference", "--out", self.proof, "--json"))
        self.assertEqual(report["declaration"], self.page.read_text())
        self.assertEqual(report["program_status"], "open")
        obj = self.proof / "component.o"
        program = self.proof / "program"
        offset, code = component.extract(obj.read_bytes(), "difference")
        self.assertEqual(code, (self.proof / "body.bin").read_bytes())
        self.assertEqual(len(code), 12)
        receipt = report["component"]["receipt"]
        self.assertEqual(receipt["Image"], digest(code))
        self.assertEqual(receipt["Linked"], digest(program.read_bytes()))
        self.assertEqual(receipt["Interface"], digest(self.page.read_bytes()))
        word = int.from_bytes(code[4:8], "little")
        self.assertEqual(word & 0xffe00c00, 0xda800400)
        altered = bytearray(obj.read_bytes())
        altered[offset + 4:offset + 8] = (word ^ 0x1000).to_bytes(4, "little")
        self.obj.write_bytes(altered)
        rejected = json.loads(self.pel("check", self.page, "--object", self.obj, "--json", status=1))
        self.assertIn("postcondition", rejected[0]["reason"])
        self.assertNotIn("receipt", rejected[0])

    def test_program_symbol(self):
        entry = self.root / "main.pel"
        entry.write_text("""pub fn at(table: &[u8], i: usize) -> usize
    requires i < table.len()
    ensures result == table[i]
{
    return table[i];
}

fn main() -> error {
    if at("abcd", 2) == 99 { return 0; }
    return 1;
}
""")
        self.page.write_text("""fn at(table: &[u8], i: usize) -> usize
    stack 0
    requires i < table.len()
    ensures result == table[i];
""")
        obj = self.proof / "component.o"
        exe = self.proof / "program"
        report = json.loads(self.pel("check", entry, "at", "--out", self.proof, "--json"))
        self.assertEqual(report["program_status"], "open")
        self.assertEqual(report["declaration"], self.page.read_text())
        self.assertEqual((self.proof / "contract.peli").read_bytes(), self.page.read_bytes())
        program = exe.read_bytes()
        checked = report["component"]["receipt"]
        self.assertEqual(checked["Interface"], digest(self.page.read_bytes()))
        self.assertEqual(checked["Linked"], digest(program))
        original = obj.read_bytes()
        offset, image = component.extract(original, "at")
        self.assertEqual(image, (self.proof / "body.bin").read_bytes())
        self.assertIn((0xd4200000).to_bytes(4, "little"), image)
        self.assertEqual(checked["Image"], digest(image))
        self.page.write_text(report["declaration"].replace("    requires", "  requires"))
        replay = ["verify", self.proof, self.page, "--object", obj, "--program", exe, "--json"]
        receipt = json.loads(self.pel(*replay))["receipt"]
        self.assertEqual(receipt["Policy"], checked["Policy"])
        self.assertNotEqual(receipt["Interface"], checked["Interface"])
        self.assertEqual(receipt["Interface"], digest(self.page.read_bytes()))
        self.assertEqual(receipt["Replayed"], receipt["Steps"])
        self.assertEqual(receipt["Hits"], 0)
        self.assertEqual(receipt["Symbol"], "at")
        self.assertEqual(receipt["Linked"], digest(program))
        self.assertEqual(receipt["Image"], digest(image))
        self.page.write_text(self.page.read_text().replace("== table[i]", "== 0"))
        refused = json.loads(self.pel(*replay, status=1))
        self.assertNotIn("receipt", refused)
        self.assertIn("does not prove this contract", refused["reason"])
        self.assertIn("untrusted contract.peli near line 4", refused["reason"])
        self.page.write_text(report["declaration"].replace("== table[i]", "== "))
        invalid = json.loads(self.pel(*replay, status=1))
        self.assertNotIn("receipt", invalid)
        self.assertIn("line 4", invalid["reason"])
        self.assertNotIn("machine model", invalid["reason"])
        self.page.write_text(report["declaration"])
        damaged = original[:offset] + (0xd4200020).to_bytes(4, "little") + original[offset+4:]
        obj.write_bytes(damaged)
        self.assertNotIn("receipt", json.loads(self.pel(*replay, status=1)))
        rejected = json.loads(self.pel("check", self.page, "--object", obj, "--json", status=1))
        self.assertIn("trap at byte 0", rejected[0]["reason"])

    def test_verify_group(self):
        operations = {"toggle": "x ^ y", "overflow": "x.add_high(y)", "combine": "x | y", "carry": "x.add_high(y)"}
        pages = []
        bodies = []
        for i, (name, expression) in enumerate(operations.items()):
            header = f"fn {name}(x: usize, y: usize) -> usize"
            post = f"ensures result == {expression}"
            bodies.append(f"pub {header} {post} {{ return {expression}; }}")
            path = self.root / f"local{i}.peli"
            path.write_text(f"{header} stack 0 {post};")
            pages.append(path)
        entry = self.root / "main.pel"
        entry.write_text("\n".join(bodies) + """
fn main() -> error {
    if toggle(overflow(1, 1), combine(1, carry(2, 3))) == 1 { return 0; }
    return 1;
}
""")
        self.pel("check", entry, *reversed(operations), "--out", self.proof)
        symbols = self.proof / "symbols"
        for name in operations:
            (symbols / name / "contract.peli").unlink()
        program = self.proof / "program"
        flags = ["--object", self.proof / "component.o", "--program", program, "--json"]
        report = json.loads(self.pel("verify", self.proof, *pages, *flags, "--python"))
        self.assertTrue(report["accepted"])
        self.assertEqual(report["program_status"], "open")
        self.assertNotIn("receipt", report)
        self.assertEqual([r["symbol"] for r in report["components"]], list(operations))
        results = [r["component"] for r in report["components"]]
        for i, (page, result) in enumerate(zip(pages, results, strict=True)):
            receipt = result["receipt"]
            self.assertEqual(receipt["Symbol"], result["object"]["name"])
            self.assertEqual(receipt["Interface"], digest(page.read_bytes()))
            self.assertEqual(receipt["Linked"], digest(program.read_bytes()))
            if i:
                self.assertEqual(receipt["Reused"][:5], list(range(5)))
            else:
                self.assertEqual(receipt["Hits"], 0)
            self.assertEqual(receipt["PythonModelHits"], 5 if i else 0)

        shutil.copyfile(pages[0], self.page)
        self.pel("verify", self.proof, pages[0], self.page, *flags, status=2)
        pages[0].write_text(pages[0].read_text().replace("^", "|"))
        proof = symbols / "overflow" / "candidate.holproof"
        shutil.copyfile(proof, proof.with_name("piece00.holproof"))
        changed = bytearray(program.read_bytes())
        changed[results[2]["program"]["at"]] ^= 1
        program.write_bytes(changed)
        mixed = json.loads(self.pel("verify", self.proof, *pages, *flags, status=1))
        self.assertFalse(mixed["accepted"])
        failed = [r["component"] for r in mixed["components"]]
        self.assertEqual([r["accepted"] for r in failed], [False, False, False, True])
        for result in failed[:3]:
            self.assertNotIn("receipt", result)
            self.assertTrue(result["reason"])
        self.assertIn("linked bytes differ", failed[2]["reason"])
        self.assertEqual(failed[3]["receipt"]["Linked"], digest(changed))

    def test_scaled_index(self):
        header = "fn sample(table: &[u8], x: usize) -> usize stack 0 "
        post = "ensures result == table[x.mul_high(table.len())];"
        self.page.write_text(header + "requires table.len() > 0 " + post)
        self.source.write_text("impl sample { return table[x.mul_high(table.len())]; }")
        self.build("--assume-inputs")
        self.pel("check", self.page, "--object", self.obj, "--out", self.proof)
        reply = self.replay()
        self.assertEqual(reply["receipt"]["Image"], digest((self.proof / "body.bin").read_bytes()))
        self.assertEqual(reply["receipt"]["Replayed"], reply["receipt"]["Steps"])
        self.page.write_text(header + post)
        self.replay(status=1)
        other = self.root / "empty"
        self.pel("check", self.page, "--object", self.obj, "--out", other, status=1)
        self.assertFalse(other.exists())

    def test_body_against_an_external_contract(self):
        header = "fn space(used: usize, size: usize) -> usize stack 0 requires used <= size "
        self.page.write_text(header + "ensures used + result == size;")
        self.source.write_text("impl space { return size - used; }")
        self.build()
        self.source.unlink()
        self.pel("check", self.page, "--object", self.obj, "--out", self.proof)
        receipt = self.replay("--python")["receipt"]
        self.assertEqual(receipt["Image"], digest(component.extract(self.obj.read_bytes(), "space")[1]))
        self.assertEqual(receipt["Replayed"], receipt["Steps"])
        self.assertTrue(receipt["Python"])
        self.page.write_text(header + "ensures result == size;")
        self.replay(status=1)
        refused, = json.loads(self.pel("check", self.page, "--object", self.obj, "--json", status=1))
        self.assertIn("postcondition", refused["reason"])

    def test_filter_object_diagnostics(self):
        project = ROOT / "examples/denul"
        original = (project / "compact.peli").read_text()
        obj = self.root / "objects/pel.program.o"
        self.pel("build", project, "--objects", obj.parent, "-o", self.exe)
        check = ["check", self.page, "--object", obj]
        self.page.write_text(original)
        proved, = json.loads(self.pel(*check, "--json"))
        self.assertTrue(proved["proved"])
        data = bytearray(obj.read_bytes())
        start, image = component.extract(data, "compact")
        self.assertEqual(proved["receipt"]["Image"], digest(image))
        for old, new, hint in (
            ("!= 0 { 1", "!= 2 { 1", "prefix count"),
            ("== old(data[i]),", "== 0,", "retained byte"),
            ("== old(data[j])", "== 0", "suffix"),
            ("== old(kept(data, data.len()))", "== 0", "result == 0"),
        ):
            with self.subTest(hint=hint):
                self.page.write_text(original.replace(old, new))
                refused, = json.loads(self.pel(*check, "--out", self.proof, "--json", status=1))
                self.assertFalse(refused["proved"])
                self.assertNotIn("receipt", refused)
                self.assertRegex(refused["reason"], r"^line \d+: cannot prove")
                self.assertIn(hint, refused["reason"])
                self.assertFalse(self.proof.exists())
        self.page.write_text(original.replace("ensures result", "ensures data.len() == 0, result"))
        ambiguous = self.pel(*check, status=1)
        self.assertIn("postcondition", ambiguous)
        self.assertNotIn("return value", ambiguous)
        self.page.write_text(original)
        for offset in (0, 4):
            changed = data.copy()
            changed[start + offset] ^= 1
            obj.write_bytes(changed)
            text = self.pel(*check, status=1)
            self.assertIn(f"byte offset {offset} ", text)
            self.assertNotIn("internal error", text)
            self.assertNotIn(".thy", text)
        verbose, = json.loads(self.pel(*check, "--verbose", "--json", status=1))
        self.assertIn("byte offset 4 ", verbose["reason"])
        self.assertIn(".thy: line", verbose["reason"])
        self.assertIn("|- ", verbose["reason"])

    def test_unsigned_remainder(self):
        header = "fn residue(a: usize, b: usize) -> usize stack 0 "
        self.page.write_text(header + "requires b > 0 ensures result == a % b;")
        self.source.write_text("impl residue { return a % b; }")
        self.build("--assume-inputs")
        self.source.unlink()
        self.pel("check", self.page, "--object", self.obj, "--out", self.proof)
        receipt = self.replay()["receipt"]
        image = component.extract(self.obj.read_bytes(), "residue")[1]
        self.assertEqual(receipt["Image"], digest(image))
        self.assertEqual(receipt["Replayed"], receipt["Steps"])
        for clause, reason in (
            ("ensures b > 0 ==> result == a % b;", "divisor may be 0"),
            ("requires b > 0 ensures result == 0;", "postcondition"),
        ):
            self.page.write_text(header + clause)
            refused, = json.loads(self.pel("check", self.page, "--object", self.obj, "--json", status=1))
            self.assertIn(reason, refused["reason"])
            self.assertNotIn("receipt", refused)

    def test_carry_flag(self):
        self.page.write_text("fn carry(x:usize,y:usize)->usize stack 0 ensures result == x.add_high(y);")
        self.source.write_text("impl carry { return x.add_high(y); }")
        self.build()
        self.pel("check", self.page, "--object", self.obj, "--out", self.proof)
        reply = self.replay()
        self.assertEqual(reply["receipt"]["Replayed"], reply["receipt"]["Steps"])
        self.assertEqual(reply["receipt"]["Hits"], 0)
        self.assertEqual(reply["object"]["name"], "carry")
        original = self.obj.read_bytes()
        code = (self.proof / "body.bin").read_bytes()
        offset = reply["object"]["at"]
        self.assertEqual(original[offset:offset + len(code)], code)
        select = int.from_bytes(code[4:8], "little")
        self.assertEqual(select & ~31, 0x9A9F37E0)
        wrong = (select ^ 0x1000).to_bytes(4, "little")
        self.obj.write_bytes(original[:offset + 4] + wrong + original[offset + 8:])
        self.replay(status=1)
        other = self.root / "inverted"
        self.pel("check", self.page, "--object", self.obj, "--out", other, status=1)
        self.assertFalse(other.exists())

    def test_implicit_loop_relation(self):
        self.source.write_text("""impl relay {
    let mut i = 0;
    while i < data.len() {
        out[i] = data[i];
        i = i + 1;
    }
    return data.len();
}
""")
        self.page.write_text("""fn relay(data: &[u8], out: &mut [u8]) -> usize
    requires data.len() <= out.len()
    changes out[0..data.len()]
    ensures result == data.len(),
        forall j in 0..data.len(): out[j] == data[j];
""")
        compiler = ROOT / "target/release/pel-compiler"
        command = [compiler, "object", "--ranges", "--assume-inputs", "--contract", self.page, self.source, "-o", self.obj]
        subprocess.run(command, check=True)
        image = component.extract(self.obj.read_bytes(), "relay")[1]
        self.source.unlink()
        self.pel("check", self.page, "--object", self.obj, "--out", self.proof)
        reply = self.replay()
        self.assertEqual((self.proof / "body.bin").read_bytes(), image)
        self.assertEqual(reply["receipt"]["Image"], digest(image))
        self.assertEqual(reply["receipt"]["Interface"], digest(self.page.read_bytes()))
        self.page.write_text(self.page.read_text().replace("== data[j]", "== 0"))
        self.replay(status=1)
        other = self.root / "incorrect"
        self.pel("check", self.page, "--object", self.obj, "--out", other, status=1)
        self.assertFalse(other.exists())

    def test_distinct_outputs_and_inputs(self):
        before = self.page.read_bytes()
        self.pel("build", self.source, "--contract", self.page, "--library", "-o", self.page, status=2)
        self.assertEqual(before, self.page.read_bytes())
        self.pel("build", self.source, "--contract", self.page, status=2)
        self.pel("build", self.source, "--assume-inputs", status=2)
        self.pel("check", self.page, "--object", self.obj, "--code", self.obj, status=2)
        self.pel("verify", self.proof, self.page, "--object", self.obj, "--image", self.obj, status=2)
        self.build("--assume-inputs")
        with self.assertRaises(Rejected):
            component.extract(self.obj.read_bytes(), "another")


if __name__ == "__main__":
    unittest.main()
