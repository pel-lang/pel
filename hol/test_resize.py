from copy import deepcopy
import json
from pathlib import Path
import runpy
from tempfile import TemporaryDirectory
import unittest


HERE = Path(__file__).resolve().parent
rt = runpy.run_path(str(HERE / "roundtrip.py"))
No = rt["No"]
copy_from = (HERE.parent / "lib/copy_from.pel").read_text()


class BatchBudget(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.budget = json.loads((HERE / "features.json").read_bytes())
        cls.report = json.loads((HERE.parent / "experiments/devloop/feature-batch.json").read_bytes())
        cls.assess = staticmethod(runpy.run_path(str(HERE / "loopbudget.py"))["assess_feature"])

    def test_release_budget_counts_search_and_replay(self):
        self.assertGreaterEqual(len(self.report["trials"]), 3)
        self.assertTrue(self.assess(self.report, self.budget)["passed"])
        for row in self.report["trials"]:
            self.assertEqual(row["repeat"]["proofs"]["count"], row["repeat"]["proofs"]["hits"])
            self.assertEqual(row["gather_repeat"]["proofs"]["count"], row["gather_repeat"]["proofs"]["hits"])
            self.assertEqual(row["contract"]["bodies"]["searched"], ["main"])
            self.assertEqual(row["bounded"]["bodies"]["searched"], ["buf_join__pel_u8"])

    def test_reject_missing_work_and_slow_edits(self):
        for name in ("bounded_replay", "contract_replay"):
            changed = deepcopy(self.report)
            changed["trials"][1][name]["replay"] = changed["trials"][1]["replay"]["replay"]
            with self.subTest(phase=name), self.assertRaises(ValueError):
                self.assess(changed, self.budget)
        changed = deepcopy(self.report)
        for row in changed["trials"]:
            row["repeat"]["wall_s"] += 60
        self.assertFalse(self.assess(changed, self.budget)["passed"])


class ReservationBudget(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.budget = json.loads((HERE / "features.json").read_bytes())
        cls.report = json.loads((HERE.parent / "experiments/devloop/feature-reserve.json").read_bytes())
        cls.assess = staticmethod(runpy.run_path(str(HERE / "loopbudget.py"))["assess_feature"])

    def test_release_budget_counts_search_and_replay(self):
        self.assertGreaterEqual(len(self.report["trials"]), 3)
        self.assertTrue(self.assess(self.report, self.budget)["passed"])
        for row in self.report["trials"]:
            self.assertEqual(row["repeat"]["proofs"]["count"], row["repeat"]["proofs"]["hits"])
            self.assertEqual(row["relocate_repeat"]["proofs"]["count"], row["relocate_repeat"]["proofs"]["hits"])
            self.assertEqual(row["contract"]["bodies"]["searched"], ["main"])
            self.assertEqual(row["bounded"]["bodies"]["searched"], ["append_growing__pel_u8"])

    def test_reject_missing_work_and_slow_edits(self):
        for name in ("bounded_replay", "contract_replay"):
            changed = deepcopy(self.report)
            changed["trials"][1][name]["replay"] = changed["trials"][1]["replay"]["replay"]
            with self.subTest(phase=name), self.assertRaises(ValueError):
                self.assess(changed, self.budget)
        changed = deepcopy(self.report)
        for row in changed["trials"]:
            row["repeat"]["wall_s"] += 60
        self.assertFalse(self.assess(changed, self.budget)["passed"])


class Transfers(unittest.TestCase):
    def storage(self, body):
        return rt["resize_transfers"](rt["lex"](body), [("s", "&mut [u8]"), ("t", "&mut [u64]")], {}, {})

    def transfers(self, body):
        copies = self.storage(body)
        self.assertTrue(all(template == "copy_from" for template, _ in copies))
        return {elem for _, elem in copies}

    def test_within_uses_its_own_copy_template(self):
        example = """
        with mut a = t.buffer(n, k) {
            let b = move a;
            if b.try_extend_within(i, n) { return b.len(); }
            return n;
        } else { return 0; }
        """
        self.assertEqual(self.storage(example), {("copy_within", "u64")})
        both = example.replace("return n;", "if b.try_extend(src) { return b.len(); } return n;")
        self.assertEqual(self.storage(both), {("copy_within", "u64"), ("copy_from", "u64")})
        for invalid in (example.replace("mut ", ""), example.replace("b.try", "a.try"),
                        example.replace("if b.", "t.free(b); if b."), example.replace("if b.", "b.")):
            with self.assertRaises(No):
                self.storage(invalid)

    def test_within_rejects_a_different_copy_contract_and_layout(self):
        layout = "(Pcons (Mu (r 0) (r 1) s_s) Pend)"
        use = "try_extend_within(0, n)"
        self.check("copy_within__pel_u8", layout, "s.free(b);", extension=use)
        for wrong in ("main", "copy_within__pel_u64", "copy_from__pel_u8"):
            with self.assertRaisesRegex(No, "linked type instances"):
                self.check(wrong, layout, "s.free(b);", extension=use)
        with self.assertRaisesRegex(No, "slice layout"):
            self.check("copy_within__pel_u8", layout.replace("Mu", "Ro"), "s.free(b);", extension=use)

    def test_buffer_ownership(self):
        source = """
        with a = t.buffer(n, k) {
            with b = t.alloc(m) {
                with c = a.push(v) {
                    let d = move c;
                    with e = d.truncate(m) {
                        with f = t.resize(e, p) {
                            with g = f.push(v) { return g.capacity(); } else { return f.len(); }
                        } else { return e.len(); }
                    } else { return d.len(); }
                } else { return a.len(); }
            } else { return 0; }
        } else { return 0; }
        """
        self.assertEqual(self.transfers(source), {"u64"})
        self.assertEqual(self.transfers(source.replace("let d =", "t.free(b); let d =")), set())
        for edit in ("t.alloc(n)", "s.buffer(n, k)"):
            with self.assertRaises(No):
                self.transfers(source.replace("t.buffer(n, k)", edit))
        with self.assertRaises(No):
            self.transfers(source.replace("d.truncate", "a.truncate"))

    def test_mutable_buffer_transfers(self):
        body = """
        with mut a = t.buffer(n, k) {
            if a.try_push(3) { } else { if a.try_truncate(0) {} }
            with b = t.alloc(m) {
                with mut q = t.resize(a, k) {
                    if q.try_truncate(1) { return q.len(); }
                    return q.capacity();
                } else { return a.len(); }
            } else { return a.len(); }
        } else { return 0; }
        """
        self.assertEqual(self.transfers(body), {"u64"})
        for change in ("with mut a ? t.buffer", "with mut a = t.unknown"):
            with self.assertRaises(No):
                self.transfers(body.replace("with mut a = t.buffer", change))

    def test_prefix(self):
        for before in ("", "s.free(a);"):
            body = ("with a = s.alloc(p) { with b = s.alloc(n) { " + before +
                    " let y = move b; with q = s.resize(y, k) { return q.len(); } else { return y.len(); }"
                    " } else { return 0; } } else { return 0; }")
            self.assertEqual(self.transfers(body), {"u8"} if before else set())

    def test_fallthrough(self):
        for branch in ("s.free(b);", "if k > n { return 0; } else { s.free(b); }"):
            body = ("with a = s.alloc(n) { with b = s.alloc(1) { " + branch +
                    " with q = s.resize(a, k) { return q.len(); } else { return a.len(); }"
                    " } else { return 0; } } else { return 0; }")
            self.assertFalse(self.transfers(body))

    def test_nested_pools(self):
        for declaration in ("let v = &mut t[0..n];", "let mut v: [u64; 32];"):
            body = declaration + """
                with a = v.alloc(n) {
                    with b = a.alloc(p) {
                        with c = a.alloc(1) {
                            with d = a.resize(b, k) { return d.len(); } else { return b.len(); }
                        } else { return 0; }
                    } else { return 0; }
                } else { return 0; }
            """
            self.assertEqual(self.transfers(body), {"u64"})

    def test_fragmentation(self):
        self.assertEqual(self.transfers("""
            with p = t.alloc(n) {
                with a = t.alloc(n) {
                    t.free(p);
                    with b = t.alloc(n) {
                        with q = t.resize(b, k) { return q.len(); } else { return b.len(); }
                    } else { return 0; }
                } else { return 0; }
            } else { return 0; }
        """), {"u64"})

    def test_owner_and_type(self):
        for pool in ("t", "unknown"):
            with self.assertRaisesRegex(No, "unknown owner"):
                self.transfers("with a = s.alloc(n) { with q = " + pool +
                               ".resize(a, k) { return 1; } else { return 0; } } else { return 0; }")

    def test_reserved_storage_and_siblings(self):
        source = """
        with mut b = t.buffer(n, k) {
            with x = t.alloc(1) {
                let q = move b;
                if q.try_reserve(m) { return q.capacity(); }
                return q.len();
            } else { return 0; }
        } else { return 0; }
        """
        self.assertEqual(self.transfers(source), {"u64"})
        self.assertEqual(self.transfers(source.replace("let q =", "t.free(x); let q =")), set())
        self.assertEqual(self.transfers(source.replace("t.alloc", "s.alloc")), set())
        self.assertEqual(self.transfers(source.replace("t.buffer", "s.buffer").replace("t.alloc", "s.alloc")), {"u8"})
        tail = """
        with first = s.alloc(k) {
            with mut b = s.buffer(0, n) {
                if b.try_reserve(m) { return b.capacity(); }
                return b.len();
            } else { return 0; }
        } else { return 0; }
        """
        self.assertEqual(self.transfers(tail), set())
        self.assertEqual(self.transfers(tail.replace("if b.", "s.free(first); if b.")), {"u8"})
        for original, changed in [("mut b", "b"), ("q.try", "b.try"), ("t.buffer(n, k)", "t.alloc(n)"),
                                  ("if q.", "t.free(q); if q."), ("t.buffer", "unknown.buffer")]:
            with self.subTest(changed=changed), self.assertRaises(No):
                self.transfers(source.replace(original, changed))


    def test_extend_always_links_the_copy_for_the_owning_pool(self):
        template = """
        with mut b = t.buffer(0, k) {
            let q = move b;
            if q.METHOD { return q.len(); }
            return 0;
        } else { return 0; }
        """
        for method in ("try_extend(src)", "try_extend_from(src, lo, n)"):
            source = template.replace("METHOD", method)
            self.assertEqual(self.transfers(source), {"u64"})
            self.assertEqual(self.transfers(source.replace("t.buffer", "s.buffer")), {"u8"})
            for old, new in [("mut b", "b"), ("t.buffer", "z.buffer"), ("t.buffer(0, k)", "t.alloc(k)"),
                             ("if q.", "q."), ("if q.", "if b."), ("if q.", "t.free(q); if q.")]:
                with self.subTest(old=old, new=new, method=method), self.assertRaises(No):
                    self.transfers(source.replace(old, new))
            layout = "(Pcons (Mu (r 3) (r 4) s_dst) (Pcons (Ro (r 0) (r 1) s_src) Pend))"
            self.check("copy_from__pel_u8", layout, "s.free(b);", extension=method)
            for linked in ("main", "copy_from__pel_u64", "copy_within__pel_u8"):
                with self.assertRaisesRegex(No, "linked type instances"):
                    self.check(linked, layout, extension=method)
            with self.assertRaisesRegex(No, "slice layout"):
                self.check("copy_from__pel_u8", layout.replace("Mu", "Wmu"), extension=method)

    def check(self, linked, layout, release="", reserve=False, extension=None):
        source = """
            pub fn main(s: &mut [u8], n: usize, k: usize) -> (r: usize)
                ensures r <= k
            {
                with a = s.alloc(n) {
                    with b = s.alloc(1) {
                        RELEASE
                        with q = s.resize(a, k) { return k; } else { return 0; }
                    } else { return 0; }
                } else { return 0; }
            }
        """.replace("RELEASE", release)
        if extension:
            source = source.replace("k: usize)", "k: usize, src: &[u8], lo: usize)")
            source = source.replace("with a = s.alloc(n)", "with mut a = s.buffer(0, n)")
            source = source.replace("with q = s.resize(a, k)", "if a." + extension)
        if reserve:
            source = source.replace("with a = s.alloc(n)", "with mut a = s.buffer(0, n)")
            source = source.replace("with q = s.resize(a, k)", "if a.try_reserve(k)")
        bodies = {}
        within = (extension or "").startswith("try_extend_within(")
        template = "copy_within" if within else "copy_from"
        generic = (HERE.parent / "lib/copy_within.pel").read_text() if within else copy_from
        functions, structs, _ = rt["read_source"]([source, generic], bodies)
        key = template + "__pel_u8"
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "program.thy").write_text("define image = pel_" + linked + "_machine;")
            (root / (key + "_shape.thy")).write_text("define pel_" + key + "_pieces r = " + layout + ";")
            rt["check_instances"](str(root), functions, structs, bodies, {key: {}})

    def test_reservation_requires_the_right_copy_and_layout(self):
        layout = "(Pcons (Mu (r 3) (r 4) s_dst) (Pcons (Ro (r 0) (r 1) s_src) Pend))"
        self.check("copy_from__pel_u8", layout, reserve=True)
        self.check("main", layout, "s.free(b);", reserve=True)
        for linked in ["copy_from__pel_u64", "copy_within__pel_u8", "main"]:
            with self.assertRaisesRegex(No, "linked type instances"):
                self.check(linked, layout, reserve=True)
        with self.assertRaisesRegex(No, "linked type instances"):
            self.check("copy_from__pel_u8", layout, "s.free(b);", reserve=True)
        with self.assertRaisesRegex(No, "slice layout"):
            self.check("copy_from__pel_u8", layout.replace("Ro", "Wro"), reserve=True)

    def test_implicit_specialization(self):
        layout = "(Pcons (Mu (r 3) (r 4) s_dst) (Pcons (Ro (r 0) (r 1) s_src) Pend))"
        self.check("copy_from__pel_u8", layout)
        self.check("main", layout, "s.free(b);")
        for wrong in ("main", "copy_from__pel_u64", "copy_within__pel_u8"):
            with self.assertRaisesRegex(No, "linked type instances"):
                self.check(wrong, layout)
        with self.assertRaisesRegex(No, "linked type instances"):
            self.check("copy_from__pel_u8", layout, "s.free(b);")
        with self.assertRaisesRegex(No, "slice layout"):
            self.check("copy_from__pel_u8", layout.replace("Mu", "Wmu"))


class ResizeEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((HERE.parent / "experiments/devloop/resize-checks.json").read_bytes())
        cls.validate = staticmethod(runpy.run_path(str(HERE / "release.py"))["resize_results"])
        cls.log = "\n".join(cls.record["linux_log"])

    def test_record(self):
        self.assertEqual(self.record["schema"], "pel-resize-checks-1")
        self.assertEqual(self.validate(self.record, self.log),
                         dict(exports=10, translations=2938, rejections=12, bytes=6996))

    def test_modified_evidence(self):
        def change(path, value):
            with self.subTest(field=path):
                modified = deepcopy(self.record)
                target = modified
                fields = path.split()
                for field in fields[:-1]:
                    target = target[int(field) if field.isdigit() else field]
                target[fields[-1]] = value
                with self.assertRaises((SystemExit, ValueError)):
                    self.validate(modified, self.log)

        digest = "0" * 64
        trial = "features resize trials 0 "
        for key in ("policy_sha256", "function_sha256"):
            change("resize exports resize_tail64 " + key, digest)
        change("resize functions resize_tail8 guarded", True)
        change("resize functions resize_append64 proofs", {})
        change("resize exports resize_adjust64 verified", False)
        change("resize exports resize_adjust8 checked_theorems", [])
        change("resize translations", 2937)
        change("resize edits same", [])
        change("resize rejections expired", "ok")
        change("commands 0 status", 0)
        change("linux_receivers 0 images", [])
        change("linux", ["resize-host"])
        change("resize independent", self.record["resize"]["edits"]["replay"])
        change(trial + "contract proof_sha256 program", digest)
        change(trial + "contract sources main.pel", self.record["features"]["resize"]["trials"][0]["move"]["sources"]["main.pel"])
        change(trial + "wrong code", {})
        change(trial + "recover prover_processes", 1)
        change(trial + "repeat proofs hits", 0)
        change(trial + "default code arm64-function", digest)
        change(trial + "tail_repeat proof_sha256 main_face", digest)
        change(trial + "default_replay replay", "")
        with self.assertRaises(SystemExit):
            self.validate(self.record, "")


class BatchEvidence(unittest.TestCase):
    def test_image_and_proof_must_be_reported_together(self):
        require = runpy.run_path(str(HERE / "loopbudget.py"))["require"]
        checker = HERE / "checkall.py"
        collect = runpy.run_path(str(HERE / "codegen.py"), init_globals={"require": require})["proof_sets"]
        with TemporaryDirectory() as target:
            logs = Path(target)
            roots = {key: logs / key for key in ("a", "b")}
            actual = {"a": "d" * 64, "b": "e" * 64}
            functions = {key: {"bytes": 4, "proofs": {"program": key * 64}} for key in roots}
            rows = []
            for i, (key, directory) in enumerate(roots.items()):
                rows.extend([f"image program_machine 4 {actual[key]} binding {i}\n",
                             f"file {directory}/program.holproof: 3 steps, 1 lemmas, 0 theorems, 4 bytes, "
                             f"1 sealed kept at most, 0.1 s, sha256 {key * 64}\n"])
            for lang in ("go", "py"):
                (logs / f"{lang}0.log").write_text("".join(rows))
            bound = collect(checker, logs, roots, functions, actual)
            self.assertEqual(bound["go"], bound["py"])
            for lang in ("go", "py"):
                for invalid in [rows[1:], rows[:2], [rows[0], *rows], [*rows, rows[0]],
                                [rows[0], rows[3], rows[2], rows[1]],
                                [rows[0].replace(" 4 ", " 8 "), *rows[1:]],
                                [rows[0].replace("program_machine", "other"), *rows[1:]],
                                [rows[0], rows[1].replace("program.", "main."), *rows[2:]],
                                [rows[0], rows[1].replace("a" * 64, "f" * 64), *rows[2:]]]:
                    with self.subTest(lang=lang, invalid=invalid):
                        (logs / f"{lang}0.log").write_text("".join(invalid))
                        with self.assertRaises(ValueError):
                            collect(checker, logs, roots, functions, actual)
                (logs / f"{lang}0.log").write_text("".join(rows))

    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((HERE.parent / "experiments/devloop/batch-checks.json").read_bytes())
        cls.validate = staticmethod(runpy.run_path(str(HERE / "release.py"))["batch_results"])
        cls.log = "\n".join(cls.record["linux_log"])

    def test_record(self):
        self.assertEqual(self.record["schema"], "pel-batch-checks-1")
        self.assertEqual(self.validate(self.record, self.log),
                         dict(exports=12, translations=3880, rejections=24, bytes=6960,
                              sibling=dict(exports=6, translations=2180, rejections=0, bytes=4000)))

    def test_modified_evidence(self):
        def change(path, value):
            with self.subTest(field=path):
                modified = deepcopy(self.record)
                target = modified
                fields = path.split()
                for field in fields[:-1]:
                    target = target[int(field) if field.isdigit() else field]
                target[fields[-1]] = value
                with self.assertRaises((SystemExit, ValueError)):
                    self.validate(modified, self.log)

        digest = "0" * 64
        trial = "features batch trials 0 "
        for key in ("policy_sha256", "function_sha256"):
            change("batch exports batch_join8 " + key, digest)
        change("batch functions batch_gather8 guarded", True)
        change("batch functions batch_grow_batch8 proofs buf_grow_batch__pel_u8_steps", digest)
        change("batch functions batch_join8 proofs main_code", digest)
        change("batch functions batch_replace_tail64 proofs main_shape", digest)
        change("batch independent", "")
        change("batch proof_sets go", digest)
        change("batch proof_sets py", digest)
        change("batch proof_sets", {})
        change("batch sibling", None)
        change("batch sibling policy_sha256", digest)
        change("batch sibling proof_sets", {})
        change("batch sibling proof_sets py", digest)
        change("batch sibling proof_sets go", digest)
        change("batch sibling translations", 2179)
        change("batch sibling independent", "")
        change("batch sibling linked 1 sha256", "")
        change("batch sibling functions sibling_prefix8 proofs append_prefix__pel_u8_body", digest)
        change("batch sibling functions sibling_suffix64 proofs copy_from__pel_u64_code", digest)
        change("batch sibling functions sibling_on_failure64 proofs main_body", digest)
        change("batch sibling exports sibling_on_failure8 function_sha256", digest)
        change("batch linked 1 sha256", "")
        change("batch translations", 3879)
        change("batch rejections backedge", "")
        change("batch altered", self.record["batch"]["exports"]["batch_grow_batch8"]["function_sha256"])
        change("batch edits bounded arm64-function", digest)
        change("batch edits changes bounded", ["program"])
        change("batch edits contract_replay", "")
        change("commands 13 status", 0)
        change(trial + "bounded_replay replay", "")
        change(trial + "contract rebindings kept", [])
        change(trial + "contract proof_sha256 main_code", digest)
        change(trial + "bounded proof_sha256 main_face", digest)
        change(trial + "bounded sources main.pel", digest)
        change(trial + "fixed_count proofs hits", 0)
        change(trial + "gather_repeat prover_processes", 1)
        change(trial + "wrong code", {})
        change(trial + "element proof_sha256", {})
        change(trial + "offset status", 0)
        change(trial + "count sources", self.record["features"]["batch"]["trials"][0]["element"]["sources"])
        with self.assertRaises(SystemExit):
            self.validate(self.record, "")


class ReserveEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((HERE.parent / "experiments/devloop/reserve-checks.json").read_bytes())
        cls.validate = staticmethod(runpy.run_path(str(HERE / "release.py"))["reserve_results"])
        cls.log = "\n".join(cls.record["linux_log"])

    def test_record(self):
        self.assertEqual(self.record["schema"], "pel-reserve-checks-1")
        self.assertEqual(self.validate(self.record, self.log),
                         dict(exports=8, translations=2426, rejections=17, bytes=6904))

    def test_modified_evidence(self):
        def change(path, value):
            with self.subTest(field=path):
                modified = deepcopy(self.record)
                target = modified
                fields = path.split()
                for field in fields[:-1]:
                    target = target[int(field) if field.isdigit() else field]
                target[fields[-1]] = value
                with self.assertRaises((SystemExit, ValueError)):
                    self.validate(modified, self.log)

        digest = "0" * 64
        trial = "features reserve trials 0 "
        for key in ("policy_sha256", "function_sha256"):
            change("reserve exports reserve_append8 " + key, digest)
        change("reserve functions reserve_extend8 guarded", True)
        change("reserve functions reserve_insert8 proofs buffer_insert__pel_u8_steps", digest)
        change("reserve functions reserve_append8 proofs main_code", digest)
        change("reserve functions reserve_reserve64 proofs main_shape", digest)
        change("reserve independent", "")
        change("reserve linked 1 sha256", "")
        change("reserve translations", 2425)
        change("reserve rejections backedge", "")
        change("reserve rejections local_peli", "")
        change("reserve altered", self.record["reserve"]["exports"]["reserve_insert8"]["function_sha256"])
        change("reserve edits bounded arm64-function", digest)
        change("reserve edits changes bounded", ["program"])
        change("reserve edits contract_replay", "")
        change("commands 13 status", 0)
        change(trial + "bounded_replay replay", "")
        change(trial + "contract rebindings kept", [])
        change(trial + "contract proof_sha256 main_code", digest)
        change(trial + "bounded proof_sha256 main_face", digest)
        change(trial + "bounded sources main.pel", digest)
        change(trial + "fixed_count proofs hits", 0)
        change(trial + "relocate_repeat prover_processes", 1)
        change(trial + "wrong code", {})
        change(trial + "element proof_sha256", {})
        change(trial + "offset status", 0)
        change(trial + "count sources", self.record["features"]["reserve"]["trials"][0]["element"]["sources"])
        with self.assertRaises(SystemExit):
            self.validate(self.record, "")


class SequenceEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((HERE.parent / "experiments/devloop/sequence-checks.json").read_bytes())
        cls.validate = staticmethod(runpy.run_path(str(HERE / "release.py"))["sequence_results"])
        cls.log = "\n".join(cls.record["linux_log"])

    def test_record(self):
        self.assertEqual(self.record["schema"], "pel-sequence-checks-1")
        self.assertEqual(self.validate(self.record, self.log),
                         dict(exports=8, translations=1780, rejections=20, bytes=3444))

    def test_modified_evidence(self):
        def change(path, value):
            with self.subTest(field=path):
                modified = deepcopy(self.record)
                target = modified
                fields = path.split()
                for field in fields[:-1]:
                    target = target[int(field) if field.isdigit() else field]
                target[fields[-1]] = value
                with self.assertRaises((SystemExit, ValueError)):
                    self.validate(modified, self.log)

        digest = "0" * 64
        trial = "features sequence trials 0 "
        for key in ("policy_sha256", "function_sha256"):
            change("sequence exports sequence_append8 " + key, digest)
        change("sequence functions sequence_fill8 guarded", True)
        change("sequence functions sequence_strip8 proofs buffer_strip__pel_u8_steps", digest)
        change("sequence functions sequence_append8 proofs main_code", digest)
        change("sequence functions sequence_strip64 proofs main_shape", digest)
        change("sequence independent", "")
        change("sequence linked 1 sha256", "")
        change("sequence translations", 1779)
        change("sequence rejections backedge", "")
        change("sequence altered", self.record["sequence"]["exports"]["sequence_replace8"]["function_sha256"])
        change("sequence edits bounded arm64-function", digest)
        change("sequence edits changes bounded", ["program"])
        change("sequence edits contract_replay", "")
        change("commands 20 status", 0)
        change(trial + "bounded_replay replay", "")
        change(trial + "contract rebindings kept", [])
        change(trial + "contract proof_sha256 main_code", digest)
        change(trial + "bounded proof_sha256 main_face", digest)
        change(trial + "bounded sources main.pel", digest)
        change(trial + "fixed_count proofs hits", 0)
        change(trial + "strip_repeat prover_processes", 1)
        change(trial + "wrong code", {})
        change(trial + "element proof_sha256", {})
        change(trial + "offset status", 0)
        change(trial + "count sources", self.record["features"]["sequence"]["trials"][0]["element"]["sources"])
        with self.assertRaises(SystemExit):
            self.validate(self.record, "")


class VectorEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((HERE.parent / "experiments/devloop/vector-checks.json").read_bytes())
        cls.validate = staticmethod(runpy.run_path(str(HERE / "release.py"))["vector_results"])
        cls.log = "\n".join(cls.record["linux_log"])

    def test_record(self):
        self.assertEqual(self.record["schema"], "pel-vector-checks-1")
        self.assertEqual(self.validate(self.record, self.log),
                         dict(exports=10, translations=2672, rejections=16, bytes=5176))

    def test_modified_evidence(self):
        def change(path, value):
            with self.subTest(field=path):
                modified = deepcopy(self.record)
                target = modified
                fields = path.split()
                for field in fields[:-1]:
                    target = target[int(field) if field.isdigit() else field]
                target[fields[-1]] = value
                with self.assertRaises((SystemExit, ValueError)):
                    self.validate(modified, self.log)

        digest = "0" * 64
        trial = "features vector trials 0 "
        for key in ("policy_sha256", "function_sha256"):
            change("vector exports vector_reserve64 " + key, digest)
        change("vector functions vector_reserve8 guarded", True)
        change("vector functions vector_extend64 proofs", {})
        change("vector exports vector_relocate64 verified", False)
        change("vector exports vector_relocate8 checked_theorems", [])
        change("vector translations", 2671)
        change("vector edits same", [])
        change("vector rejections expired", "ok")
        change("commands 0 status", 0)
        change("linux_receivers 0 images", [])
        change("linux", ["vector-host"])
        change("vector independent", self.record["vector"]["edits"]["replay"])
        change(trial + "contract proof_sha256 program", digest)
        change(trial + "contract sources main.pel", self.record["features"]["vector"]["trials"][0]["move"]["sources"]["main.pel"])
        for label in ("spare", "empty"):
            change(trial + label + " status", 0)
            change(trial + label + " code", {})
            change(trial + label + " proof_sha256", {})
            change(trial + "fixed_" + label + " prover_processes", 1)
            change(trial + "fixed_" + label + " proofs hits", 0)
            change(trial + "fixed_" + label + " proof_sha256 main_body", digest)
        change(trial + "empty sources", self.record["features"]["vector"]["trials"][0]["spare"]["sources"])
        change(trial + "spare sources main.pel", digest)
        change(trial + "wrong code", {})
        change(trial + "recover prover_processes", 1)
        change(trial + "repeat proofs hits", 0)
        change(trial + "default code arm64-function", digest)
        change(trial + "tail_repeat proof_sha256 main_face", digest)
        change(trial + "default_replay replay", "")
        with self.assertRaises(SystemExit):
            self.validate(self.record, "")


class HandoffEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.record = json.loads((HERE.parent / "experiments/devloop/handoff-checks.json").read_bytes())
        cls.validate = staticmethod(runpy.run_path(str(HERE / "release.py"))["handoff_results"])
        cls.log = "\n".join(cls.record["linux_log"])

    def test_record(self):
        self.assertEqual(self.record["schema"], "pel-handoff-checks-1")
        self.assertEqual(self.validate(self.record, self.log),
                         dict(exports=17, owners=6, rejections=13, refused=27, c_cases=1523, rust_cases=65536))
        with self.assertRaises(SystemExit):
            self.validate(self.record, "")

    def test_receipts_and_replay(self):
        forged = "0" * 64
        receipt = "handoff exports handoff_append8 "
        mutations = {
            "linux": ["handoff-host"],
            "linux_receivers": [],
            "linux_receivers 0 policy_sha256": forged,
            "linux_receivers 0 images": [],
            "linux_receivers 0 phase": "other",
            "handoff linked 1 sha256": forged,
            "handoff independent": "",
            "handoff proof_sets go": forged,
            "handoff proof_sets py": forged,
            "handoff functions handoff_copy8 proofs main_body": forged,
            "handoff functions handoff_copy8 bodies main_body": 1,
            "handoff functions handoff_copy8 bodies": {},
            "handoff altered": self.record["handoff"]["code"]["handoff_push_all8"],
            "handoff edits lend arm64-function": forged,
            "handoff edits callee": self.record["handoff"]["edits"]["lend"],
            "handoff images original": "00",
            "handoff rejections callee_bound caller": "push_all8",
            "handoff rejections callee_growth replacement": "other_face",
            "handoff images rejected past_capacity": forged,
            "handoff images rejected swapped_arguments": forged,
            "handoff images rejected excessive_length": forged,
            "handoff images rejected": {},
            "handoff refused": 0,
            "handoff translations": 1,
            "commands 0 status": 0,
            receipt + "verified": False,
            receipt + "function_sha256": forged,
            receipt + "policy_sha256": forged,
            receipt + "stack_bytes": 0,
            receipt + "checked_theorems": [],
            receipt + "inference_steps": 0,
            receipt + "target": "other",
        }
        for path, value in mutations.items():
            with self.subTest(field=path):
                row = deepcopy(self.record)
                field = row
                *prefix, key = path.split()
                for part in prefix:
                    field = field[int(part) if part.isdigit() else part]
                field[key] = value
                with self.assertRaises((SystemExit, ValueError)):
                    self.validate(row, self.log)


if __name__ == "__main__":
    unittest.main()
