import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import platform
import struct
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import Rejected, Session, digest

CORE = Path(__file__).resolve().parents[1]
ROOT = CORE.parent
EXAMPLES = CORE / "examples"
BIN = ROOT / "target/release"


def example(name):
    return (EXAMPLES / (name + ".pel")).read_bytes()


def declaration(name):
    return (EXAMPLES / name / "interface.peli").read_bytes()


def files(root):
    return {kind: (root / (kind + ".thy")).read_bytes() for kind in ("policy", "proof")}


class Verification(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.work = Path(directory.name)
        cls.session = Session(BIN, ROOT / "prover/theories")
        cls.addClassCleanup(cls.session.close)

    def test_examples(self):
        for path in sorted(EXAMPLES.glob("*.pel")):
            with self.subTest(name=path.name):
                r = self.session.check(path.read_bytes())
                self.assertTrue(r["OK"])
                self.assertEqual(r["Files"], 10)
                self.assertGreater(r["Bytes"], 0)
                self.assertEqual(r["Input"], digest(path.read_bytes()))

    def test_sources_and_images_are_distinct(self):
        source = example("exchange")
        compiled = self.session.check(source)
        other = bytes.fromhex("e90300aa080080d22069683822692838c0035fd6")
        external = self.session.check(source, image=other)
        self.assertEqual(compiled["Reference"], external["Reference"])
        self.assertNotEqual(compiled["Image"], external["Image"])
        self.assertEqual(external["Image"], digest(other))
        self.assertEqual(external["Mode"], "external")
        with self.assertRaises(Rejected):
            self.session.check(source, image=bytes(4))
        with self.assertRaises(Rejected):
            self.session.check(source, image=bytes.fromhex("c0035fd6"))
        with self.assertRaises(Rejected):
            self.session.check(source, image=other[:-1])

    def test_rejected_source_has_no_export(self):
        s = example("exchange")
        stage = example("stage")
        search = example("find_byte")
        cases = [
            (s, b"page.len() >= 1", b"page.len() == 0, page.len() >= 1", "witness"),
            (s, b"page.len() >= 1", b"page[0] == 7, page.len() >= 1", "access"),
            (s, b"let previous", b"let dead = page[1]; let previous", "access"),
            (s, b"let previous", b"page[0] = 256; let previous", "byte"),
            (
                s,
                b"let previous",
                b"let dead = 18446744073709551615 + 1; let previous",
                "addition",
            ),
            (stage, b"staged[1]", b"page[1]", "assertion"),
            (search, b"xs[j] !=", b"xs[j] ==", "postcondition"),
            (search, b"result < xs.len()", b"result <= xs.len()", "access"),
        ]
        for src, old, new, cause in cases:
            bad = src.replace(old, new)
            out = self.work / "rejected"
            self.assertNotEqual(src, bad)
            with self.subTest(reason=cause), self.assertRaisesRegex(Rejected, cause):
                self.session.check(bad, output=out)
            self.assertFalse(out.exists())

    def test_loop_control(self):
        source = example("find_from")
        out = self.work / "loop"
        current = self.session.check(source, output=out)
        top_tested = bytes.fromhex(
            "e80303aa1f0101eb02010054096868383f0102eb61000054"
            "e00308aac0035fd608050091f8ffff17e00301aac0035fd6"
        )
        other = self.session.check(source, image=top_tested)
        self.assertEqual(current["Reference"], other["Reference"])
        self.assertNotEqual(current["Image"], other["Image"])
        self.assertEqual(other["Reused"], list(range(8)))
        body = (out / "body.bin").read_bytes()
        for index, delta in [(4, 1), (5, 1024), (5, -1024), (7, -32)]:
            raw = bytearray(body)
            at = index * 4
            old = struct.unpack_from("<I", raw, at)[0]
            struct.pack_into("<I", raw, at, old + delta)
            with self.assertRaises(Rejected):
                self.session.check(source, image=raw)
            self.assertEqual(self.session.check(source)["Hits"], 10)
        alternative = source.replace(b"xs[i] == target", b"xs[i] != target").replace(
            b"return i;\n        }", b"continue;\n        }\n        return i;"
        )
        self.session.check(alternative)
        self.session.check(b"""fn first(data:&[u8], limit:usize)->usize
            ensures result<=data.len()
            {
                for i in 0..data.len() {
                    if i < limit { continue; }
                    if data[i] == 4 { return i; }
                }
                return data.len();
            }""")

    def link(self, host, name, clients):
        if platform.machine() not in ("arm64", "aarch64") or sys.platform not in (
            "linux",
            "darwin",
        ):
            self.skipTest("native AArch64 required")
        target = "macos" if sys.platform == "darwin" else "linux"
        exe = self.work / name
        objects = []
        for symbol, options in clients.items():
            out = self.work / ("linked-" + symbol)
            self.session.check(example(symbol), output=out, **options)
            obj = self.work / (symbol + ".o")
            obj.write_bytes(
                subprocess.check_output(
                    [BIN / "pel-receive", "--object", target, symbol],
                    input=(out / "body.bin").read_bytes(),
                )
            )
            objects.append(obj)
        subprocess.run(
            ["cc", "-Wall", "-Wextra", "-Werror", "-O2", host, *objects, "-o", exe],
            check=True,
        )
        data = exe.read_bytes()
        for symbol, options in clients.items():
            out = self.work / ("linked-" + symbol)
            chosen = {k: v for k, v in options.items() if k != "proof"}
            r = self.session.receive(
                None if "interface" in chosen else example(symbol),
                out,
                **chosen,
                linked=(exe, symbol),
            )
            self.assertEqual(r["Linked"], digest(data))
            self.assertEqual(r["Symbol"], symbol)
            self.assertEqual(r["Platform"], target + "-arm64")
        return exe

    def test_linked_readers(self):
        program = self.link(
            CORE / "tests/readers.c",
            "readers",
            {
                "frames": {"prefix": (EXAMPLES / "frames/frame.pel").read_bytes()},
                "decimal": {"prefix": (EXAMPLES / "decimal/digit.pel").read_bytes()},
                "count": {},
                "words": {},
                "common": {"interface": declaration("common")},
                "transfer": {"interface": declaration("transfer")},
                "copy_bytes": {"interface": declaration("copy_bytes")},
                "fill": {"interface": declaration("fill")},
                "replace": {"interface": declaration("replace")},
            },
        )
        traces = [
            self.work / ("linked-" + name) / "source.holproof"
            for name in ("words", "decimal", "frames")
        ]
        subprocess.run([program, *traces], check=True, timeout=20)

    def test_linked_log(self):
        chosen = files(EXAMPLES / "append")
        log = self.link(
            EXAMPLES / "append/host.c",
            "log",
            {
                "prefix": {},
                "advance": {},
                "append": chosen,
                "recover": {"prefix": (EXAMPLES / "recover/record.pel").read_bytes()},
            },
        )
        data = log.read_bytes()
        policy = chosen["policy"]
        out = self.work / "linked-append"
        subprocess.run([log], check=True, timeout=10)
        with self.assertRaisesRegex(Rejected, "symbol"):
            self.session.receive(
                example("append"), out, policy=policy, linked=(log, "other")
            )
        code = (out / "body.bin").read_bytes()
        self.assertEqual(data.count(code), 1)
        broken = self.work / "changed"
        broken.write_bytes(data.replace(code, bytes(len(code))))
        with self.assertRaisesRegex(Rejected, "linked bytes differ"):
            self.session.receive(
                example("append"), out, policy=policy, linked=(broken, "append")
            )

    def test_prefix_policies(self):
        for name, relation in (
            ("recover", "record"),
            ("frames", "frame"),
            ("decimal", "digit"),
        ):
            with self.subTest(source=name):
                source = example(name)
                spec = (EXAMPLES / name / (relation + ".pel")).read_bytes()
                out = self.work / ("contract-" + name)
                r = self.session.check(source, output=out, prefix=spec)
                self.assertEqual(r["Files"], 12)
                self.assertEqual(r["Relation"], digest(spec))
                self.assertEqual(
                    self.session.receive(source, out, prefix=spec)["Hits"], 12
                )
                (out / "relation.pel").write_bytes(b"ignored")
                (out / "policy.thy").write_bytes(b"ignored")
                self.assertEqual(
                    self.session.receive(source, out, prefix=spec)["Relation"],
                    digest(spec),
                )
                with self.assertRaisesRegex(Rejected, "choose a local policy"):
                    self.session.receive(source, out)
                changed = spec.replace(b"end ==", b"end !=")
                with self.assertRaises(Rejected):
                    self.session.receive(source, out, prefix=changed)
                with self.assertRaises(Rejected):
                    self.session.check(source, prefix=changed)
                self.assertEqual(
                    self.session.receive(source, out, prefix=spec)["Hits"], 12
                )

    def test_recovery_requires_an_exact_boundary(self):
        src = example("recover")
        spec = (EXAMPLES / "recover/record.pel").read_bytes()
        for wrong, refusal in (
            (src.replace(b"op > 1", b"op > 2"), "consumes a valid segment"),
            (
                src.replace(b"size > remaining", b"size >= remaining"),
                "ends a maximal prefix",
            ),
        ):
            with self.subTest(failure=refusal):
                self.assertTrue(self.session.check(wrong)["OK"])
                with self.assertRaisesRegex(Rejected, refusal):
                    self.session.check(wrong, prefix=spec)
                self.assertTrue(self.session.check(src, prefix=spec)["OK"])

    def test_progress_and_carried_state(self):
        recover = example("recover")
        count = example("count")
        for source, reason in (
            (recover.replace(b"return at;", b"continue;", 1), "progress"),
            (recover.replace(b"remaining < 3", b"remaining < 2"), "access"),
            (count.replace(b"hits + 1", b"hits + 2"), "addition"),
            (count.replace(b"result <=", b"result <"), "postcondition"),
        ):
            with self.subTest(reason=reason), self.assertRaisesRegex(Rejected, reason):
                self.session.check(source)

    def test_loop_invariants_and_parallel_updates(self):
        count = example("count")
        guarded = count.replace(b"if bytes[i]", b"if hits > i {return 0;} if bytes[i]")
        original = self.session.check(count)
        updated = self.session.check(guarded)
        self.assertEqual(original["Image"], updated["Image"])
        self.assertNotEqual(original["Reference"], updated["Reference"])
        self.session.check(b"""fn rotate(data:&[u8],x:usize,y:usize,z:usize)->usize{
            let mut a=x; let mut b=y; let mut c=z;
            for i in 0..data.len(){let saved=a; a=b; b=c; c=saved;}
            return a;
        }""")

    def test_nonzero_origins_and_loop_results(self):
        scan = b"""fn next(data:&[u8], start:usize)->usize
            requires start<=data.len()
            ensures result>=start, result<=data.len()
        {
            let mut at=start;
            while at<data.len() {
                let size=data[at]+1;
                if size>data.len()-at {return at;}
                at=at+size;
            }
            return at;
        }"""
        largest = b"""fn largest(data:&[u8], floor:u8)->u8 {
            let mut best=floor;
            for i in 0..data.len(){if data[i]>best{best=data[i];}}
            return best;
        }"""
        flag = b"""enum Flag {Clear, Set}
        fn status(data:&[u8])->Flag {
            let mut flag=Flag::Clear;
            for i in 0..data.len(){if data[i]==10{flag=Flag::Set;}}
            return flag;
        }"""
        for source in (scan, largest, flag):
            with self.subTest(source=source):
                self.assertTrue(self.session.check(source)["OK"])
        with self.assertRaisesRegex(Rejected, "postcondition"):
            self.session.check(largest.replace(b"floor:u8", b"floor:usize"))
        with self.assertRaisesRegex(Rejected, "postcondition"):
            self.session.check(scan.replace(b"requires start<=data.len()", b""))

    def test_small_programs(self):
        for src in (
            b"fn constant() -> usize { return 2; }",
            b"fn before(x: usize) -> usize requires x > 0 { return x - 1; }",
            b"fn min(x: usize, y: usize) -> usize { if x < y { return x; } return y; }",
        ):
            with self.subTest(source=src):
                self.assertTrue(self.session.check(src)["OK"])

    def test_obligation_invalidation(self):
        s = example("stage")
        current = self.session.check(s)
        same = self.session.check(s)
        self.assertEqual(same["Hits"], 10)
        self.assertEqual(same["Replayed"], 0)
        weaker = s.replace(b"assert staged[1] == key", b"assert staged[1] < 256")
        edit = self.session.check(weaker)
        self.assertEqual(edit["Reused"], [0, 1, 2, 3, 4, 5, 8])
        self.assertGreater(edit["Replayed"], 0)
        self.assertNotEqual(edit["Demands"], current["Demands"])
        self.assertEqual(edit["Candidate"], current["Candidate"])
        renamed = self.session.check(weaker.replace(b"saved", b"before"))
        self.assertEqual(renamed["Hits"], 10)
        self.assertNotEqual(edit["Input"], renamed["Input"])
        change = s.replace(b"page.len() >= 2", b"page.len() >= 3")
        changed = self.session.check(change)
        self.assertEqual(changed["Reused"], list(range(5)))
        self.assertEqual(changed["Image"], current["Image"])
        self.assertNotEqual(changed["Reference"], current["Reference"])

    def test_edits_are_isolated(self):
        src = example("prefix")
        changes = [
            src.replace(b"return 2;", f"return {i};".encode(), 1) for i in range(8, 15)
        ]
        with ThreadPoolExecutor(max_workers=3) as pool:
            results = list(pool.map(self.session.check, changes))
        self.assertEqual([r["Input"] for r in results], list(map(digest, changes)))
        self.assertEqual(len({r["Image"] for r in results}), len(changes))

    def test_client_requirements(self):
        chosen = files(EXAMPLES / "append")
        source = example("append")
        out = self.work / "append"
        valid = self.session.check(source, output=out, **chosen)
        self.assertEqual(valid["Files"], 12)
        for mutation, failed in [
            (
                source.replace(b"return Action::Trim;", b"return Action::Write;", 1),
                "step_order",
            ),
            (source.replace(b"total > 0", b"total > 1"), "all_inputs"),
        ]:
            alone = self.session.check(mutation)
            self.assertEqual(alone["Files"], 10)
            if failed == "all_inputs":
                self.assertEqual(alone["Image"], valid["Image"])
            with self.assertRaisesRegex(Rejected, failed):
                self.session.check(mutation, **chosen)
            self.assertEqual(self.session.check(source, **chosen)["Hits"], 12)
        with self.assertRaisesRegex(Rejected, "expected policy"):
            self.session.check(
                source,
                policy=chosen["policy"],
                proof=b"theorem applies: guaranteed body\nproof apply delivered qed\n",
            )
        with self.assertRaisesRegex(Rejected, "choose a local policy"):
            self.session.receive(source, out)
        with self.assertRaises(Rejected):
            self.session.receive(
                source, out, policy=chosen["policy"].replace(b"r 0 < 5", b"r 0 < 9")
            )
        with self.assertRaises(Rejected):
            self.session.check(source, policy=chosen["policy"])
        for file in (
            "input.pel",
            "reference.thy",
            "client.thy",
            "request.json",
            "receipt.json",
            "demands.holproof",
            "policy.holproof",
            "arm.holproof",
        ):
            (out / file).write_text("The sender does not select this input.")
        with Session(BIN, ROOT / "prover/theories", ROOT / "hol/check.py") as other:
            r = other.receive(source, out, policy=chosen["policy"])
            self.assertEqual(r["Replayed"], r["Steps"])
            self.assertEqual(r["Image"], valid["Image"])
            self.assertTrue(r["Python"])

    def test_received_proofs(self):
        src = example("exchange")
        out = self.work / "sent"
        self.session.check(src, output=out)
        original = self.session.receive(src, out)
        self.assertEqual(original["Hits"], 10)
        cold = json.loads(
            subprocess.check_output([BIN / "pel-receive", out / "request.json"])
        )
        self.assertTrue(cold["OK"])
        self.assertEqual(cold["Hits"], 0)
        self.assertEqual(cold["Delivery"], original["Delivery"])
        with self.assertRaises(FileExistsError):
            self.session.check(src, output=out)
        with self.assertRaises(Rejected):
            self.session.receive(
                src.replace(b"page.len() >= 1", b"page.len() >= 2"), out
            )
        with self.assertRaises(Rejected):
            self.session.receive(src, out, image=bytes(original["Bytes"]))
        for role in (
            "source.holproof",
            "candidate.holproof",
            "delivery.holproof",
            "body.bin",
        ):
            with self.subTest(role=role):
                path = out / role
                before = path.read_bytes()
                path.write_bytes(before[: len(before) // 2])
                with self.assertRaises(Rejected):
                    self.session.receive(src, out)
                path.write_bytes(before)
                self.assertEqual(self.session.receive(src, out)["Hits"], 10)
        (out / "delivery.holproof").write_bytes(
            (out / "candidate.holproof").read_bytes()
        )
        with self.assertRaises(Rejected):
            self.session.receive(src, out)

    def test_interface_uses_only_a_local_declaration(self):
        src = example("common")
        api = declaration("common")
        out = self.work / "public"
        report = self.session.check(src, output=out, compact=True, interface=api)
        roles = ("reference", "demands", "source", "candidate", "delivery", "client")
        self.assertEqual(
            {f.name for f in out.iterdir()},
            {"body.bin", *(k + ".holproof" for k in roles)},
        )
        with self.assertRaisesRegex(Rejected, "local source or contract"):
            self.session.receive(None, out)
        with self.assertRaises(Rejected):
            self.session.receive(None, out, interface=api, policy=b"")
        with self.assertRaises(Rejected):
            self.session.receive(None, out, interface=src)
        with Session(BIN, ROOT / "prover/theories", ROOT / "hol/check.py") as other:
            cold = other.receive(None, out, interface=api)
        self.assertEqual(cold["Hits"], 0)
        self.assertEqual(cold["Interface"], digest(api))
        self.assertIsNone(cold["Input"])
        self.assertTrue(cold["Python"])
        for key in ["Image", "Policy", "Client", "Steps"]:
            self.assertEqual(report[key], cold[key])
        (out / "input.pel").write_bytes(b"ignored")
        (out / "policy.holproof").write_bytes(b"ignored")
        for name in ("reference", "demands", "client"):
            file = out / (name + ".holproof")
            original = file.read_bytes()
            file.write_bytes(original[:-40])
            with self.subTest(role=name), self.assertRaises(Rejected):
                self.session.receive(None, out, interface=api)
            file.write_bytes(original)
            self.assertEqual(self.session.receive(None, out, interface=api)["Hits"], 12)
        wrong = api.replace(b"a[i] == b[i]", b"a[i] != b[i]")
        with self.assertRaises(Rejected):
            self.session.receive(None, out, interface=wrong)
        with self.assertRaises(Rejected):
            self.session.receive(None, out, interface=api, image=bytes(report["Bytes"]))
        same = self.session.receive(
            None, out, interface=api.replace(b"common", b"prefix")
        )
        self.assertEqual(same["Policy"], cold["Policy"])
        self.assertNotEqual(same["Interface"], cold["Interface"])

    def test_interface_is_shared_across_implementations(self):
        src = example("common")
        api = declaration("common")
        swapped = (
            src.replace(b"0..left.len()", b"0..right.len()")
            .replace(b"i >= right.len()", b"i >= left.len()")
            .replace(b"return left.len();", b"return right.len();")
        )
        one = self.session.check(src, interface=api)
        two = self.session.check(swapped, interface=api)
        self.assertNotEqual(one["Reference"], two["Reference"])
        self.assertNotEqual(one["Image"], two["Image"])
        self.assertEqual(one["Policy"], two["Policy"])
        self.assertIn(10, two["Reused"])
        restricted = src.replace(b"ensures", b"requires left.len() > 0 ensures")
        self.assertEqual(one["Image"], self.session.check(restricted)["Image"])
        weaker = b"fn common(a:&[u8],b:&[u8])->usize ensures result<=a.len();"
        kept = self.session.check(src, interface=weaker)
        self.assertEqual(one["Image"], kept["Image"])
        self.assertNotEqual(one["Policy"], kept["Policy"])
        for source, claim in (
            (restricted, api),
            (src, api.replace(b"result <= a.len()", b"result == 0")),
            (src, api.replace(b"!= b[result]", b"== b[result]")),
            (src, api.replace(b"-> usize", b"-> u8")),
            (src, api.replace(b"ensures", b"requires a.len()==1,a.len()==2 ensures")),
            (src, api.replace(b"ensures", b"requires a[0]==0 ensures")),
        ):
            with self.subTest(claim=claim), self.assertRaises(Rejected):
                self.session.check(source, interface=claim)

    def test_interface_preserves_unowned_memory(self):
        src = example("transfer")
        api = declaration("transfer")
        self.assertTrue(self.session.check(src, interface=api)["OK"])
        with self.assertRaises(Rejected):
            self.session.check(src, interface=api.replace(b"&mut", b"&"))
        with self.assertRaises(Rejected):
            self.session.check(src, interface=api.replace(b"old(to[i])", b"to[i]"))
        bad = src.replace(b"    dst[at] = src[from];", b"").replace(
            b", dst[at] == old(src[from])", b""
        )
        self.assertTrue(self.session.check(bad)["OK"])
        with self.assertRaises(Rejected):
            self.session.check(bad, interface=api)
        self.session.check(b"""fn swap(a:&mut [u8],b:&mut [u8])->u8
            requires a.len()>0, b.len()>0
            ensures a[0]==old(b[0]), b[0]==old(a[0]), result==old(a[0])
        {let x=a[0]; a[0]=b[0]; b[0]=x; return x;}""")

    def test_updates_preserve_every_required_byte(self):
        src = example("copy_bytes")
        api = declaration("copy_bytes")
        replace = example("replace")
        out = self.work / "updates"
        receipt = self.session.check(src, interface=api, compact=True, output=out)
        for program, before, after, reason in (
            (src, b"dst[i] = src[i]", b"dst[i] = 0", "postcondition"),
            (src, b"dst[j] == old", b"dst[j] != old", "postcondition"),
            (src, b"src.len() <=", b"src.len() >=", "access"),
            (replace, b"bytes[i] == before", b"bytes[i] != before", "postcondition"),
            (replace, b"bytes[i] = after", b"bytes[i] = 0", "postcondition"),
        ):
            other = program.replace(before, after)
            self.assertNotEqual(program, other)
            with self.subTest(before=before), self.assertRaisesRegex(Rejected, reason):
                self.session.check(other)
        weak = (
            src.split(b"ensures")[0]
            + b"""ensures result == src.len()
        {for i in 0..src.len(){dst[i]=0;} return src.len();}"""
        )
        self.assertTrue(self.session.check(weak)["OK"])
        with self.assertRaises(Rejected):
            self.session.check(weak, interface=api)
        incorrect = api.replace(b"dst[j] == old", b"dst[j] != old")
        with self.assertRaises(Rejected):
            self.session.receive(None, out, interface=incorrect)
        image = bytearray((out / "body.bin").read_bytes())
        body = bytes(image)
        self.assertEqual(len(body), receipt["Bytes"])
        store = next(
            i
            for i in range(0, len(body), 4)
            if body[i + 3] == 0x38 and not body[i + 2] & 64
        )
        image[store] ^= 1
        with self.assertRaises(Rejected):
            self.session.check(src, image=bytes(image))
        self.assertEqual(
            self.session.receive(None, out, interface=api)["Image"], receipt["Image"]
        )

    def test_result_width_is_checked_on_all_paths(self):
        api = b"fn level(x:usize)->u8;"
        source = b"""fn level(x:usize)->u8
            ensures result<=255
        {if x<256 {return x;} return 255;}"""
        self.assertTrue(self.session.check(source, interface=api)["OK"])
        for clause in (b"result<=256", b"x<256 ==> result<=255", b"result<257"):
            bad = source.replace(b"result<=255", clause).replace(
                b"return 255", b"return 256"
            )
            with (
                self.subTest(clause=clause),
                self.assertRaisesRegex(Rejected, "postcondition"),
            ):
                self.session.check(bad, interface=api)

    def test_raw_contract_is_stronger_than_one_bound(self):
        src = example("prefix")
        with self.assertRaises(Rejected):
            self.session.check(src, image=bytes.fromhex("000080d2c0035fd6"))
        out = self.work / "lookup"
        strong = example("lookup")
        self.assertEqual(self.session.check(strong, output=out)["Bytes"], 8)
        weak = strong.replace(b"requires index < data.len()", b"").replace(
            b"ensures result == data[index]",
            b"ensures index < data.len() ==> result == data[index]",
        )
        self.session.check(weak)
        with self.assertRaises(Rejected):
            self.session.check(weak, image=(out / "body.bin").read_bytes())


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--bin", type=Path, default=BIN)
    args, other = parser.parse_known_args()
    BIN = args.bin.resolve()
    unittest.main(argv=[sys.argv[0], *other], verbosity=2)
