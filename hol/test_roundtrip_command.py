from hashlib import sha256
import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch


ROUND = runpy.run_path(str(Path(__file__).with_name("roundtrip.py")))


def compare(source, face):
    functions, structs, enums = ROUND["read_source"]([source])
    (name, contract), = functions.items()
    return ROUND["one"](name, contract, face, structs, enums)


def value(source, body):
    return compare(source, {"vrequires": ([], "T"), "vensures": ([("v_r", "num")], body)})


class ProofInputs(unittest.TestCase):
    def test_scope_preserves_contracts_and_generic_calls(self):
        source = """pub fn first<T>(s: &[T]) -> (r: usize)
            requires s.len() > 0
            ensures r == s[0]
        {
            return s[0];
        }
        pub fn main(s: &[u8]) -> (r: usize)
            requires s.len() > 0,
            ensures r == s[0]
        {
            let x = first::<u8>(s);
            return x;
        }"""
        for clause in ("using ()", "using (law, other,)"):
            bodies = {}
            scoped = source.replace("requires s.len() > 0,", f"requires s.len() > 0, {clause}")
            functions, structs, _ = ROUND["read_source"]([scoped], bodies)
            self.assertEqual(functions["main"], ROUND["read_source"]([source])[0]["main"])
            self.assertEqual(ROUND["instances"](bodies, functions, structs), {"first__pel_u8"})

    def test_bad_scope_cannot_hide_a_later_clause(self):
        for clause in ("using (bad, bad)", "using () using (bad)", "using (bad"):
            source = f"pub fn main(x: usize) -> (r: usize) {clause} ensures r == x {{ return x; }}"
            self.assertIn("error", ROUND["read_source"]([source])[0]["main"])


class AddressTests(unittest.TestCase):
    source = """pub fn watch(fd: usize, rows: &[u64], timeout: &mut [u64]) -> (r: usize)
        nonnull timeout
        ensures event.count() == 1, event[0] == r
        waits as event
        = "watch.thy";"""
    layout = r"""define pel_watch_spec (U:num -> bool) (V:num -> bool) (r:num -> num) (h:num -> num) (t:elog) (Q:num -> (num -> num) -> elog -> bool) =
        evlog t /\ ?s_rows s_timeout. sq_len s_rows = r 2 /\ readq U h (r 1) (r 2) (sq_at s_rows) /\
        r 2 < 1152921504606846976 /\
        0 < r 3 /\ sq_len s_timeout = r 4 /\ readq U h (r 3) (r 4) (sq_at s_timeout) /\
        r 4 < 1152921504606846976 /\ (!p. r 3 <= p /\ p < r 3 + 8 * r 4 ==> V p) /\
        (!i j. i < 8 * r 4 ==> j < 8 * r 2 ==> ~(r 3 + i = r 1 + j)) /\
        pel_watch_call (r 0) s_rows s_timeout t
        (\v w t1. !h1. sq_len w = r 4 /\ (!i. i < r 4 ==> load 8 h1 (r 3 + 8 * i) = sq_at w i) ==> Q v h1 t1);"""

    def check(self, source, layout):
        f = ROUND["read_source"]([source])[0]["watch"]
        ROUND["check_addresses"]("watch", f, layout)
        return f

    def test_word_address_and_wait_event(self):
        f = self.check(self.source, self.layout)
        self.assertEqual(f["extra"], [("nonnull", "timeout"), ("view", "event", 9, ("num", 0))])
        self.assertEqual(ROUND["frame_text"]([f["extra"][1]]), r"(!pel_k. 3 <= pel_k /\ ~(pel_k = 9) ==> n_sys pel_k = 0)")

    def test_address_binding(self):
        for old, changed in [
            ("(U:num -> bool) (V:num -> bool)", "(V:num -> bool) (U:num -> bool)"),
            ("(r:num -> num) (h:num -> num)", "(h:num -> num) (r:num -> num)"),
            ("0 < r 3", "0 < r 4"), ("0 < r 3", "0 < r 1"), ("0 < r 3", "T"),
            ("0 < r 3", "0 < r 3 \\/ T"), ("0 < r 3", "0 < r 3 /\\ 0 < r 3"),
            ("readq U h (r 3)", "reads U h (r 3)"), ("readq U h (r 3)", "readq U h (r 1)"),
            ("(sq_at s_timeout)", "(sq_at s_rows)"), ("(r 0) s_rows s_timeout", "(r 0) s_timeout s_rows"),
            ("0 < r 3", "F /\\ 0 < r 3"), ("0 < r 3", "0 < r 3 /\\ r 3 < 1"),
            ("load 8 h1", "load 1 h1"), ("r 3 + 8 * i", "r 1 + 8 * i"),
            ("V p", "T"), ("r 3 + i = r 1 + j", "r 3 + i = r 3 + j"),
            ("Q v h1 t1", "Q v h1 t"), ("evlog t", "evlog t /\\ F"),
        ]:
            with self.subTest(changed=changed), self.assertRaises(ROUND["No"]):
                self.check(self.source, self.layout.replace(old, changed))
        for target in ["", "nonnull rows", "nonnull fd", "nonnull timeout nonnull timeout"]:
            with self.subTest(target=target), self.assertRaises(ROUND["No"]):
                self.check(self.source.replace("nonnull timeout", target), self.layout)

    def test_linked_address_requires_its_face(self):
        functions = ROUND["read_source"]([self.source])[0]
        files = {"watch_shape.thy": "define pel_watch_requires = T;\n"}
        with patch.object(Path, "read_text", lambda p: files[p.name]), \
                patch("os.listdir", lambda _: list(files)):
            with self.assertRaisesRegex(ROUND["No"], "missing register specification"):
                ROUND["faces"](".", {"watch"}, functions)
            files["watch_face.thy"] = self.layout
            self.assertIn("watch", ROUND["faces"](".", {"watch"}, functions))
            files["watch_face.thy"] += "\n" + self.layout
            with self.assertRaisesRegex(ROUND["No"], "duplicate register specification"):
                ROUND["faces"](".", {"watch"}, functions)


class CommandEntry(unittest.TestCase):
    closed = r"""theorem program_contract: !m0 lo hi p. aligned p /\ loaded program_machine m0 p /\ lo <= p /\ p + program_size <= hi /\ hi < WORD ==>
  meets2 tlog (sys_conv lo hi m0) 96 pel_main_writes pel_main_allowed pel_main_spec p
proof
"""
    opened = r"""theorem program_contract: !m0 lo hi p bud. aligned p /\ loaded program_machine m0 p /\ lo <= p /\ p + program_size <= hi /\ hi < WORD ==>
  meets2x tlog (sys_conv lo hi m0) 496 pel_main_writes pel_main_allowed pel_main_spec (\a h t y. espent bud y /\ pel_main_allowed a h t y) p
proof
"""

    def command(self, events="writes"):
        source = """pub fn main(space: &mut [u8], words: &[u8]) -> (status: usize)
            requires space.len() == 1048576, words.len() <= 1048576
            ensures status == 0
            free space[0..]
            %s
        { return 0; }""" % events
        return ROUND["read_source"]([source])[0]["main"]

    def setUp(self):
        self.check = ROUND["command_contract"]
        self.inputs = [("s_space", "seq"), ("s_words", "seq")]
        self.outputs = [("t_space", "seq"), ("v_status", "num")]
        self.io = [("s_read", "seq"), ("n_read", "num"), ("s_write", "seq"), ("n_write", "num")]
        self.face = {
            "requires": (self.inputs, r"(sq_len s_space = 1048576) /\ (sq_len s_words <= 1048576)"),
            "may": (self.inputs + [("t", "elog"), ("t1", "elog")], "io_ok 0 0 t t1"),
            "ensures": (self.inputs + self.outputs + self.io, "v_status = 0"),
        }

    def test_target_selection(self):
        target = ROUND["command_target"]
        self.assertTrue(target('path = "driver"\n target="command" # argv'))
        self.assertFalse(target('# target = "command"\ntarget = "stream"'))
        self.assertFalse(target('name = "command"'))
        with self.assertRaises(ROUND["No"]):
            target('target = "command"\ntarget = "stream"')

    def test_free_clauses_match_the_reachable_functions(self):
        helper = """pub fn put(buf: &mut [u8], n: usize) -> (r: usize)
            requires n < buf.len()
            ensures r <= n
            free r, buf[buf.len() - (n + 1)..]
        { return n; }
        pub fn unused() -> (r: usize) free r { return 0; }"""
        fns = ROUND["read_source"]([helper])[0]
        fns["main"] = self.command()
        names = {"main", "put"}
        marks = ["main: free space[0..]", "put: free r, buf[(buf.len() - (n + 1))..]"]
        check = ROUND["command_freedom"]
        check(fns, names, {"free": marks})
        check(fns, names, {"free": marks[::-1]})
        for changed in (None, [], marks[1:], marks * 2, marks + ["unused: free r"],
                        [marks[0], marks[1].replace("n + 1", "n - 1")],
                        [marks[0].replace("space", "words"), marks[1]],
                        [marks[0], marks[1].replace("r, ", "")], [marks[0], None]):
            with self.subTest(marks=changed), self.assertRaises(ROUND["No"]):
                check(fns, names, {"free": changed})

    def test_added_free_annotation(self):
        fns = ROUND["read_source"](["pub fn done() -> (r: usize) ensures r == 0 { return 0; }"])[0]
        check = ROUND["command_freedom"]
        check(fns, {"done"}, {"free": []})
        with self.assertRaises(ROUND["No"]):
            check(fns, {"done"}, {"free": ["done: free r"]})

    def test_synthesized_spare_is_separate(self):
        source = """struct Line { tag: usize, text: own [u8] }
            pub fn clear(x: &mut Line) {}
            pub fn make(s: &mut [u8]) -> (b: own s) {}
            pub fn pass(b: own [u8]) -> (c: own b) {}
            pub fn reset(b: &mut own [u8]) {}
            pub fn take(a: &mut arena [u8]) -> (b: own a) {}"""
        fns = ROUND["read_source"]([source])[0]
        spare = [
            "clear: free pel__field_1_0_text[pel__record_4_0_4_Line_n_3_tag_b_4_text[2]..]",
            "make: free s[pel__made_s..]",
            "pass: free pel__own_b[pel__give_b..]",
            "reset: free pel__own_b[pel__new_b..]",
        ]
        check = ROUND["command_freedom"]
        clauses = check(fns, fns, {"free": [], "owner_spare": spare})
        self.assertEqual(clauses["take"], [])
        self.assertEqual(clauses["reset"], ["pel__own_b[pel__new_b..]"])
        for report in ({"free": []}, {"free": spare}, {"free": [], "owner_spare": spare * 2}):
            with self.subTest(report=report), self.assertRaises(ROUND["No"]):
                check(fns, fns, report)

    def test_linked_ordinary_interfaces(self):
        face = "define pel_%s_requires = T;\ndefine pel_%s_ensures = T;\n"
        files = {
            "program.thy": "define program_image = pel_main_machine;\n",
            "program.uses": "/deps/child_body.lib\n/deps/program_pack4.lib\n",
            "program_pack4.thy": "define group = pel_nested_machine;\n",
            "main_face.thy": face % ("main", "main"),
            "child_face.thy": face % ("child", "child"),
            "nested_face.thy": face % ("nested", "nested"),
            "unused_face.thy": face % ("unused", "unused"),
        }
        with patch.object(Path, "is_file", lambda p: p.name in files), \
                patch.object(Path, "read_text", lambda p: files[p.name]), \
                patch("os.listdir", lambda _: list(files)):
            names = ROUND["command_units"](".")
            self.assertEqual(names, {"main", "child", "nested"})
            faces = ROUND["faces"]
            self.assertEqual(set(faces(".", names)), names)
            for unit in names:
                key = unit + "_face.thy"
                original = files.pop(key)
                with self.subTest(unit=unit), self.assertRaisesRegex(ROUND["No"], "missing linked interfaces"):
                    faces(".", names)
                files[key] = original
            files["child_shape.thy"] = "define pel_child_requires = T;"
            with self.assertRaisesRegex(ROUND["No"], "duplicate definition"):
                faces(".", names)
            del files["child_shape.thy"]
            files["incorrect_face.thy"] = files.pop("child_face.thy")
            with self.assertRaisesRegex(ROUND["No"], "misplaced definition"):
                faces(".", names)

    def test_record_correspondence(self):
        fns = {"main": self.command(), "helper": self.command()}
        report = {"free": [f"{n}: free space[0..]" for n in fns], "open": []}
        face = b"interface"
        record = dict(function="helper", marked="free space[0..]", face=sha256(face).hexdigest(),
                      result={"name": "status", "free": False}, bytes=[{"owner": "space", "free": "space[0..]"}],
                      exact_mode=[])
        files = {"report.json": json.dumps(report).encode(), "main_face.thy": face, "helper_face.thy": face,
                 "main.freedom.json": json.dumps(dict(record, function="main")).encode(),
                 "helper.freedom.json": json.dumps(record).encode()}
        check = ROUND["command_records"]
        with patch.object(Path, "read_bytes", lambda p: files[p.name]):
            check(".", fns, fns)
            for change in (dict(function="main"), dict(face="wrong"), dict(marked="free space[1..]"),
                           dict(bytes=[]), dict(bytes=[{"owner": "words", "free": "space[0..]"}]),
                           dict(result={"name": "status", "free": True}), dict(exact_mode=["missing proof"])):
                files["helper.freedom.json"] = json.dumps(dict(record, **change)).encode()
                with self.subTest(change=change), self.assertRaises(ROUND["No"]):
                    check(".", fns, fns)

    def test_unmarked_helper_cannot_disappear(self):
        fns = ROUND["read_source"](["pub fn quiet() -> (r: usize) ensures r == 0 { return 0; }"])[0]
        record = dict(function="quiet", face=sha256(b"face").hexdigest(), exact_mode=[], bytes=[],
                      result={"name": "r", "free": False})
        files = {"report.json": b'{"free": [], "open": []}', "quiet_face.thy": b"face"}

        def read(p):
            if p.name not in files:
                raise FileNotFoundError(p.name)
            return files[p.name]

        check = ROUND["command_records"]
        with patch.object(Path, "read_bytes", read):
            with self.assertRaisesRegex(FileNotFoundError, "quiet.freedom.json"):
                check(".", fns, fns)
            files["quiet.freedom.json"] = json.dumps(record).encode()
            check(".", fns, fns)
            files["quiet.freedom.json"] = json.dumps(dict(record, marked="free r")).encode()
            with self.assertRaisesRegex(ROUND["No"], "differs from source"):
                check(".", fns, fns)

    def test_source_binds_both_slice_positions(self):
        main = self.command()
        self.check(main, self.face, self.closed)
        swap = self.inputs[::-1]
        may = self.face["may"][0]
        full = self.face["ensures"][0]
        for updates in (
            {"requires": swap, "may": swap + may[2:]},
            {"may": self.inputs + may[2:][::-1]},
            {"ensures": swap + full[2:]},
            {"ensures": self.inputs + [("t_words", "seq")] + full[3:]},
            {"ensures": full[:3] + [("v_other", "num")] + self.io},
            {"ensures": full[:4] + [("extra", "seq")] + self.io},
            {"ensures": full[:4] + self.io[::-1]},
            {"ensures": full[:-1]},
        ):
            changed = {k: (updates.get(k, args), text) for k, (args, text) in self.face.items()}
            with self.subTest(updates=updates), self.assertRaisesRegex(ROUND["No"], "binders"):
                self.check(main, changed, self.closed)
        for params in (main["params"][::-1], [("space", "& mut [ u64 ]"), main["params"][1]]):
            with self.subTest(params=params), self.assertRaisesRegex(ROUND["No"], "command main"):
                self.check(dict(main, params=params), self.face, self.closed)

    def test_command_convention_is_local_to_program_contract(self):
        main = self.command("reads\n may not return")
        face = dict(self.face, may=(self.face["may"][0], "io_any t t1"))
        self.check(main, face, self.opened)
        self.check(self.command(), self.face, self.closed + self.opened.replace("program_contract", "helper"))
        for program in (self.closed, self.opened * 2, self.opened.replace("program_contract", "helper"),
                        self.opened.replace("meets2x", "meets2"), self.opened.replace("p bud.", "p."),
                        self.opened.replace("espent bud y", "espent bud t"),
                        self.opened.replace("pel_main_allowed a h t y", "pel_main_allowed a h y t"),
                        self.opened.replace("sys_conv lo hi m0", "sys_conv hi lo m0")):
            with self.subTest(program=program), self.assertRaisesRegex(ROUND["No"], "program_contract"):
                self.check(main, face, program)
        with self.assertRaisesRegex(ROUND["No"], "may not return"):
            self.check(self.command("reads"), face, self.opened)

    def test_system_observations_include_both_logs(self):
        main = self.command("reads any file as data\n writes\n may not return")
        full = self.face["ensures"][0] + [
            ("s_sys", "num -> seq"), ("n_sys", "num -> num"),
            ("x_sys", "num -> num -> num -> seq"), ("m_sys", "num -> num -> num -> num"),
            ("p_sys", "elog"), ("e_sys", "elog"),
        ]
        face = dict(self.face, may=(self.face["may"][0], "sys_any t t1"), ensures=(full, "v_status = 0"))
        self.check(main, face, self.opened)
        for binders in (full[:-2], full[:-2] + full[-2:][::-1], full[:-4] + full[-2:]):
            with self.subTest(binders=binders), self.assertRaisesRegex(ROUND["No"], "ensures binders"):
                self.check(main, dict(face, ensures=(binders, "v_status = 0")), self.opened)

    def test_read_count_is_present_only_when_used(self):
        reads = "reads at most 1 time, at most 8 bytes"
        main = self.command(reads)
        counted = self.command("ensures read.count() <= 1\n " + reads)
        face = dict(self.face, may=(self.face["may"][0], "rd_ok 1 8 t t1"))
        prefix = self.inputs + self.outputs
        for source, length, other in ((main, 1, 2), (counted, 2, 1)):
            with self.subTest(length=length):
                self.check(source, dict(face, ensures=(prefix + self.io[:length], "v_status = 0")), self.closed)
                with self.assertRaisesRegex(ROUND["No"], "ensures binders"):
                    self.check(source, dict(face, ensures=(prefix + self.io[:other], "v_status = 0")), self.closed)


class CommandRoundTrip(unittest.TestCase):
    def test_throughout_binds_both_histories_to_the_same_claim(self):
        source = """pub fn monitor() -> (r: usize)
            ensures r == 0
            reads file 3 as a
            writes file 3 as b
            throughout safe(a, b)
            may not return
        { return 0; }"""
        binders = [
            ("v_r", "num"), ("s_read", "seq"), ("n_read", "num"),
            ("s_write", "seq"), ("n_write", "num"),
            ("s_sys", "num -> seq"), ("n_sys", "num -> num"),
            ("x_sys", "num -> num -> num -> seq"), ("m_sys", "num -> num -> num -> num"),
            ("p_sys", "elog"), ("e_sys", "elog"),
        ]
        fixed = " /\\ ".join([
            "(v_r = 0)", "(n_write = 0)", "(sq_len s_write = 0)", "(n_read = 0)", "(sq_len s_read = 0)",
            "(!pel_k. 3 <= pel_k /\\ ~(pel_k = 51) /\\ ~(pel_k = 52) ==> n_sys pel_k = 0)",
        ])
        allowed = "sys_any t t1 /\\ watches 51 52 spec_safe t t1"
        returned = fixed + " /\\ (prefixes e_sys 51 52 spec_safe)"

        def read(live, post, src=source):
            return compare(src, {
                "requires": ([], "T"),
                "may": ([("t", "elog"), ("t1", "elog")], live),
                "ensures": (binders, post),
            })

        self.assertEqual(read(allowed, returned)[0:2], ([], 0))
        for change in ["52 51 spec_safe", "51 68 spec_safe", "51 52 spec_other"]:
            self.assertGreater(read(allowed.replace("51 52 spec_safe", change), returned)[1], 0)
            self.assertGreater(read(allowed, returned.replace("51 52 spec_safe", change))[1], 0)
        self.assertGreater(read("sys_any t t1", returned)[1], 0)
        self.assertGreater(read(allowed, fixed)[1], 0)
        self.assertGreater(read(allowed, returned, source.replace("safe(a, b)", "safe(a, a)"))[1], 0)
        self.assertGreater(read(allowed, returned, source.replace("throughout safe(a, b)", ""))[1], 0)

    def test_packed_result_retains_its_type(self):
        source = """struct Reply { value: u32, status: u32 }
            pub fn reply() -> (r: Reply) ensures r.status == 0 {
                return Reply { value: 0, status: 0 };
            }"""
        body = "(spec_Reply_status (dec_Reply (MOD v_r 4294967296) (DIV v_r 4294967296)) = 0)"
        self.assertEqual(value(source, body), ([], 0, 1, 0))
        self.assertGreater(value(source, body.replace("DIV", "MOD"))[1], 0)

    def test_implicit_tag_bound_is_required(self):
        source = """enum Mode { Start, Stop, Wait }
            pub fn mode() -> (r: Mode) { return Mode::Wait; }"""
        self.assertEqual(value(source, "(v_r < 3)"), ([], 0, 0, 1))
        for body in ("T", "(v_r < 4)"):
            self.assertGreater(value(source, body)[1], 0)

    def test_open_result_and_all_file_views(self):
        source = """pub fn get() -> (fd: usize)
            ensures made.count() == names.count(), made.before(made) == names.len(), !was_open(fd)
            opens file fd as made
            views opens as names
        { return 0; }"""
        binders = [
            ("v_fd", "num"), ("s_read", "seq"), ("n_read", "num"),
            ("s_write", "seq"), ("n_write", "num"),
            ("s_sys", "num -> seq"), ("n_sys", "num -> num"),
            ("x_sys", "num -> num -> num -> seq"), ("m_sys", "num -> num -> num -> num"),
            ("p_sys", "elog"), ("e_sys", "elog"),
        ]
        kind = "(16 * v_fd + 5)"
        index = f"(DIFF (n_sys {kind}) 1)"
        body = " /\\ ".join([
            f"(m_sys v_fd {index} {kind} = anycount 5 e_sys)",
            f"(kpre {kind} {kind} (cut e_sys v_fd {index}) = sq_len (anyseq 5 e_sys))",
            "(~zheld p_sys v_fd)",
            "(n_write = 0)", "(sq_len s_write = 0)", "(n_read = 0)", "(sq_len s_read = 0)",
            f"(!pel_k. 3 <= pel_k /\\ ~(pel_k = {kind}) ==> n_sys pel_k = 0)",
        ])

        def read(text):
            return compare(source, {
                "requires": ([], "T"),
                "may": ([("t", "elog"), ("t1", "elog")], "sys_any t t1"),
                "ensures": (binders, text),
            })

        self.assertEqual(read(body), ([], 0, 9, 1))
        for old, new in ((index, "n_fd"), (f"cut e_sys v_fd {index}", "cut e_sys v_fd n_fd"),
                         ("anycount 5", "anycount 6"), ("anyseq 5", "anyseq 6"),
                         ("zheld p_sys", "zheld e_sys"), ("n_sys pel_k = 0", "n_sys pel_k = 1")):
            with self.subTest(old=old):
                self.assertGreater(read(body.replace(old, new, 1))[1], 0)


if __name__ == "__main__":
    unittest.main()
