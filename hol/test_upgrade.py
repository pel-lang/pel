import hashlib
import json
from pathlib import Path
import runpy
import tarfile
import tempfile
import unittest


upgrade = runpy.run_path(str(Path(__file__).with_name("upgrade.py")))
sha = upgrade["sha"]


class ReleaseInputs(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()

    def test_manifest(self):
        parse = upgrade["manifest"]
        tag = "a" * 64
        row = tag + "  leading/tree with spaces"
        self.assertEqual(parse(row), {"leading/tree with spaces": tag})
        for bad in ("", "broken", row + "\n" + row, "b" * 63 + "  p", "z" * 64 + "  file",
                    tag + "  ../p", tag + "  ./p", tag + "  a//b", tag + "  /tmp/test", tag + "  ."):
            with self.subTest(value=bad), self.assertRaises(ValueError):
                parse(bad)

    def test_manifest_pin_and_status(self):
        root = self.root
        for name in ["source.sha256", "pel-tools-macos-arm64.tar.gz", "pel-tools-linux-arm64.tar.gz"]:
            (root / name).write_text(name)
        report = dict(passed=True, seconds=dict.fromkeys(upgrade["STAGES"], 1),
                      source_sha256=sha(root / "source.sha256"), archive_sha256=sha(root / "pel-tools-macos-arm64.tar.gz"),
                      linux_archive_sha256=sha(root / "pel-tools-linux-arm64.tar.gz"))

        def save(data):
            (root / "result.json").write_text(json.dumps(data))
            keys = root / "SHA256SUMS"
            keys.write_text("".join(f"{sha(f)}  {f.name}\n" for f in sorted(root.iterdir()) if f != keys))
            return sha(keys)

        check = upgrade["inspect_release"]
        pin = save(report)
        self.assertEqual(check(root, pin)[2]["manifest_sha256"], pin)
        with self.assertRaises(ValueError):
            check(root, "0" * 64)
        (root / "source.sha256").write_text("edited")
        with self.assertRaises(ValueError):
            check(root, pin)
        (root / "source.sha256").write_text("source.sha256")
        for update in (dict(passed=False), dict(seconds={}), dict(source_sha256=""), dict(linux_archive_sha256="")):
            with self.assertRaises(ValueError):
                check(root, save(report | update))

    def test_unpack(self):
        kit = self.root / "pel-tools"
        kit.mkdir()
        (kit / "bin").mkdir()
        tool = kit / "bin/pel"
        tool.write_bytes(b"compiler")
        listing = kit / "SHA256SUMS"
        listing.write_text(sha(tool) + "  bin/pel\n")
        archive = self.root / "pel-tools-macos-arm64.tar.gz"
        items = {str(p.relative_to(self.root)): sha(p) for p in [tool, listing]}
        files = {archive.name: archive}

        def trial(key):
            with tarfile.open(archive, "w:gz") as output:
                output.add(kit, arcname=kit.name)
            return upgrade["unpack"](files, items, "macos", self.root / key)

        self.assertEqual((trial("ok") / "bin/pel").read_bytes(), b"compiler")
        tool.write_bytes(b"changed")
        with self.assertRaises(ValueError):
            trial("different")
        tool.write_bytes(b"compiler")
        (kit / "alias").symlink_to(tool)
        with self.assertRaises(ValueError):
            trial("alias")

    def test_selected_sources(self):
        directory = self.root / "examples/one"
        directory.mkdir(parents=True)
        names = ["approved.lock", "approved.text", "main.pel"]
        for name in names:
            (directory / name).write_text(name)
        listing = self.root / "source.sha256"
        listing.write_text("".join(f"{sha(directory / name)}  examples/one/{name}\n" for name in names))
        self.assertEqual(set(upgrade["project_files"](self.root, listing)["one"]), set(names))
        (directory / "approved.text").write_text("changed")
        with self.assertRaises(ValueError):
            upgrade["project_files"](self.root, listing)

    def test_bound_targets(self):
        code = b"image"
        (self.root / "program.bin").write_bytes(code)
        (self.root / "program.holproof").write_text("trace")
        image = self.root / "app.linux"
        image.write_bytes(b"header" + code)
        target = dict(file=image.name, sha256=sha(image), target="linux-arm64", entry_theorem="program_traces")
        data = dict(linked_bytes=len(code), shape="events", targets=[target])
        collect = upgrade["artifacts"]
        self.assertEqual(collect(self.root, data)[image.name], sha(image))
        for targets in ([], [target, target], [dict(target, sha256="0" * 64)], [dict(target, entry_theorem=None)]):
            with self.assertRaises(ValueError):
                collect(self.root, dict(data, targets=targets))
        image.write_bytes(b"other")
        target["sha256"] = sha(image)
        with self.assertRaises(ValueError):
            collect(self.root, data)


class StepReview(unittest.TestCase):
    @staticmethod
    def bound(n):
        return (rf"steps <= {n} (pel_main_steps: !f q n. installed pel_main_code f q /\ q + pel_main_size < WORD ==> "
                rf"meets_in (\r. {n}) f q n pel_main_writes pel_main_spec)")

    @staticmethod
    def files(facts):
        lock, text = "# pel approve: main and every trust fn\n", ""
        for key, statement in facts:
            header = key + " " + hashlib.sha256(statement.encode()).hexdigest() + "\n"
            lock += header
            text += header + statement + "\n\n"
        return lock.encode(), text.encode()

    def setUp(self):
        self.fixed = ("main.ensures", "same")
        self.key = "main.proved.steps"
        self.old = self.files([self.fixed, (self.key, self.bound(27))])
        self.new = self.files([self.fixed, (self.key, self.bound(15))])
        self.expected = {self.key: dict(previous=27, candidate=15)}

    def test_exact_tighter_steps(self):
        changes = upgrade["tighter_steps"](self.old, self.new)
        self.assertEqual(changes, self.expected)
        self.assertEqual(upgrade["step_bound"]("main", self.bound(15)), 15)

    def test_two_kits_refresh_step_bounds(self):
        compare = upgrade["step_comparison"]
        def case(a, b, name="main", pin="start"):
            return {name: dict(previous=pin, changes={self.key: dict(previous=a, candidate=b)})}
        first = case(27, 15)
        for old, new, result in (({}, first, (27, 15)), (first, first, (15, 15)), (first, case(27, 12), (15, 12))):
            before, after = result
            bounds = compare(old, new)["main"]["changes"]
            self.assertEqual(bounds, {self.key: dict(previous=before, candidate=after)})
        for other in ({}, case(27, 17), case(28, 14), case(27, 13, "child"), case(27, 13, pin="unrelated"),
                      {"main": dict(previous="start", changes={"other.proved.steps": self.expected[self.key]})}):
            with self.subTest(other=other), self.assertRaises(ValueError):
                compare(first, other)

    def test_different_terms(self):
        for invalid in (self.bound(15).replace("meets_in", "meets"), self.bound(15).replace(r"\r. 15", r"\r. 27"),
                        self.bound(15).replace("pel_main_writes", "pel_other_writes"),
                        self.bound(15).replace("installed", "given"), self.bound(15).replace("< WORD", "<= WORD"),
                        self.bound(15).replace("main", "other"), self.bound(0), self.bound(1 << 64),
                        self.bound("015"), self.bound("1 + input.len()"), self.bound(15) + " extra"):
            with self.subTest(statement=invalid), self.assertRaises(ValueError):
                upgrade["step_bound"]("main", invalid)

    def test_different_approval(self):
        a = self.fixed
        b = (self.key, self.bound(15))
        for other in (self.old, self.files([a, (self.key, self.bound(28))]),
                      self.files([b]), self.files([b, a]), self.files([a, b, ("extra", "text")]),
                      self.files([a, a, b]), self.files([("main.ensures", "changed"), b]),
                      self.files([a, ("other.proved.steps", b[1])]), (self.old[0], self.new[1]),
                      (self.new[0].replace(b"main and every trust fn", b"every function"), self.new[1]),
                      (self.new[0], self.new[1].replace(b"same", b"changed")), (self.new[0], self.new[1] + b"\n")):
            with self.subTest(files=other), self.assertRaises(ValueError):
                upgrade["tighter_steps"](self.old, other)

    def test_copy_only(self):
        with tempfile.TemporaryDirectory() as temp:
            source = Path(temp).resolve()
            project = source / "copy"
            project.mkdir()
            for home, files in ((source, self.old), (project, self.new)):
                (home / "approved.lock").write_bytes(files[0])
                (home / "approved.text").write_bytes(files[1])
                (home / "main.pel").write_bytes(b"program")
            inputs = {p.name: sha(p) for p in source.iterdir() if p.is_file()}
            with self.assertRaises(ValueError):
                upgrade["contents"](project, inputs)
            changed, proposal = upgrade["candidate_inputs"](project, source, inputs)
            self.assertEqual(proposal["changes"], self.expected)
            self.assertEqual(changed, inputs | proposal["candidate"])
            self.assertEqual(upgrade["candidate_inputs"](project, source, changed), (changed, {}))
            (project / "main.pel").write_bytes(b"modified")
            with self.assertRaises(ValueError):
                upgrade["candidate_inputs"](project, source, inputs)
            upgrade["contents"](source, inputs)

    def test_report_requires_the_same_changes(self):
        report = upgrade["report"]
        record = {k: None for k in ("exact", "stack_bytes", "given", "targets")}
        record.update(schema="pel-report-1", lock_sha256="lock", approval="all", contract_theorem="program_machine_code",
                      shape="arena", linked_bytes=8, assumptions=[], updated_facts=[self.key], steps_bound="15")
        args = ({"mode": "all"}, "lock")
        with self.assertRaises(ValueError):
            report(json.dumps(record), *args)
        self.assertEqual(report(json.dumps(record), *args, self.expected)["updated_facts"], [self.key])
        for invalid in (dict(steps_bound="27"), dict(updated_facts=[]), dict(assumptions=["pending"]),
                        dict(updated_facts=["other.proved.steps"]), dict(updated_facts=[self.key, self.key])):
            with self.subTest(update=invalid), self.assertRaises(ValueError):
                report(json.dumps(record | invalid), *args, self.expected)


class UnboundedReasons(unittest.TestCase):
    old = "unbounded (compiled: 2 loops: only one loop is counted for now)"
    new = "unbounded (compiled: a loop in the code that is not the counted loop)"

    @staticmethod
    def digest(text):
        return hashlib.sha256(text.encode()).hexdigest()

    @classmethod
    def form(cls, stored, rows, **update):
        lock = "# pel approve: main and every trust fn\n" + "".join(f"{k} {cls.digest(t)}\n" for k, _, t, _ in rows)
        items = [dict(key=k, kind=kind, change="same" if p is None else "changed", sha256=cls.digest(t), text=t, previous=p)
                 for k, kind, t, p in rows]
        record = dict(schema="pel-review-1", mode="main-and-trusted", previous_mode="main-and-trusted",
                      previous_lock_sha256=hashlib.sha256(stored[0]).hexdigest(), proposed_lock_sha256=cls.digest(lock),
                      assumptions=[], missing_facts=[], changes=sum(p is not None for *_, p in rows), items=items)
        return json.dumps(record | update)

    def setUp(self):
        self.facts = [("main.ensures", "contract", "same"), ("main.proved.steps", "fact", self.old),
                      ("half.proved.stack", "fact", "unbounded (recursion)")]
        self.stored = StepReview.files([(k, t) for k, _, t in self.facts])
        self.lock = hashlib.sha256(self.stored[0]).hexdigest()

    def rows(self, changes):
        return [(k, kind, changes.get(k, t), t if k in changes else None) for k, kind, t in self.facts]

    def check(self, raw, stored=None):
        return upgrade["reviewed"](raw, self.lock, stored or self.stored)

    def test_changed_reasons(self):
        for changes in ({"main.proved.steps": self.new}, {"main.proved.steps": self.new, "half.proved.stack": "unbounded (calls)"}):
            summary, found = self.check(self.form(self.stored, self.rows(changes)))
            self.assertEqual(summary, dict(mode="main-and-trusted", changes=len(changes), items=3, missing=[], assumptions=[]))
            self.assertEqual(found, {k: dict(previous=dict((r[0], r[2]) for r in self.facts)[k], candidate=v,
                                             previous_sha256=self.digest(dict((r[0], r[2]) for r in self.facts)[k]),
                                             candidate_sha256=self.digest(v)) for k, v in changes.items()})
        same = self.form(self.stored, self.rows({}))
        self.assertEqual(self.check(same)[1], {})
        self.assertEqual(upgrade["reviewed"](same, self.lock), (upgrade["review"](same, self.lock), {}))

    def test_without_option(self):
        raw = self.form(self.stored, self.rows({"main.proved.steps": self.new}))
        for check in (lambda: upgrade["review"](raw, self.lock), lambda: upgrade["reviewed"](raw, self.lock)):
            with self.assertRaisesRegex(ValueError, "explicit review"):
                check()

    def test_other_changes(self):
        bounded = StepReview.bound(15)
        key = "main.proved.steps"
        stored = StepReview.files([("main.ensures", "same"), (key, bounded), ("half.proved.stack", "unbounded (recursion)")])
        lock = hashlib.sha256(stored[0]).hexdigest()
        rows = [("main.ensures", "contract", "same", None), (key, "fact", self.new, bounded),
                ("half.proved.stack", "fact", "unbounded (recursion)", None)]
        with self.assertRaisesRegex(ValueError, "explicit review"):
            upgrade["reviewed"](self.form(stored, rows), lock, stored)
        steps = {key: self.new}
        for changes in ({key: bounded}, {key: "unbounded"}, {key: "unbounded ()"}, {key: self.new + " extra"},
                        {key: "unbounded (a)\n(b)"}, {"main.ensures": "changed"}, {"main.ensures": "changed"} | steps,
                        {key: "bounded (compiled)"}):
            with self.subTest(changes=changes), self.assertRaisesRegex(ValueError, "explicit review"):
                self.check(self.form(self.stored, self.rows(changes)))
        fact = [("main.ensures", "contract", "same"), ("main.exact.result", "fact", self.old)]
        for facts, changed in ((fact, "main.exact.result"), (self.facts[:1] + [(key, "contract", self.old)], key),
                               ([("main.proved.steps.extra", "fact", self.old)], "main.proved.steps.extra")):
            self.facts = facts
            stored = StepReview.files([(k, t) for k, _, t in facts])
            self.lock = hashlib.sha256(stored[0]).hexdigest()
            with self.subTest(facts=facts), self.assertRaisesRegex(ValueError, "explicit review|inconsistent"):
                self.check(self.form(stored, self.rows({changed: self.new})), stored)

    def test_entries(self):
        rows = self.rows({"main.proved.steps": self.new})
        extra = ("other.proved.steps", "fact", self.new, None)
        added = ("other.proved.steps", "fact", self.new, "unbounded (x)")
        for changed in (rows[:2], rows + [extra], rows + [added], [rows[1], rows[0], rows[2]], rows[:1] + rows[2:]):
            with self.subTest(rows=changed), self.assertRaisesRegex(ValueError, "explicit review"):
                self.check(self.form(self.stored, changed))
        raw = self.form(self.stored, rows)
        data = json.loads(raw)
        wrong = [dict(data, proposed_lock_sha256=self.lock), dict(data, proposed_lock_sha256="0" * 64),
                 dict(data, changes=2), dict(data, changes=0), dict(data, previous_lock_sha256="0" * 64),
                 dict(data, mode="all"), dict(data, schema="pel-review-0")]
        for index, field, value in ((1, "previous", self.new), (1, "previous", "unbounded (other)"), (1, "kind", "contract"),
                                    (1, "change", "added"), (1, "sha256", self.digest(self.old)), (0, "previous", "same"),
                                    (0, "text", "other"), (2, "previous", self.facts[2][2])):
            items = [dict(item) for item in data["items"]]
            items[index][field] = value
            wrong.append(dict(data, items=items))
        for record in wrong:
            with self.subTest(record=record), self.assertRaises(ValueError):
                self.check(json.dumps(record))
        for stored in ((self.stored[0] + b"extra 0\n", self.stored[1]), (self.stored[0], self.stored[1] + b"x")):
            with self.assertRaises(ValueError):
                self.check(raw, stored)


class RecoveryChecks(unittest.TestCase):
    def test_approvals(self):
        lock = hashlib.sha256(b"approved").hexdigest()
        form = dict(schema="pel-review-1", previous_mode="all", mode="all", changes=0, items=[dict(change="same")],
                    assumptions=[], missing_facts=[], previous_lock_sha256=lock, proposed_lock_sha256=lock)
        check = upgrade["review"]
        self.assertEqual(check(json.dumps(form), lock)["items"], 1)
        for change in (dict(changes=1), dict(previous_mode=None), dict(proposed_lock_sha256=""),
                       dict(items=[dict(change="different")]), dict(previous_lock_sha256="0" * 64)):
            with self.assertRaises(ValueError):
                check(json.dumps(form | change), lock)

    def test_full_replay(self):
        text = "checked: 3 traces, 4 inferences, 25 bytes by check.go; 3 traces, 4 inferences, 25 bytes by check.py; unchecked: 0"
        self.assertEqual(upgrade["replay"](text), dict(traces=3, inferences=4, bytes=25))
        for bad in ("unchecked: 1", text[:-1] + "1", text.replace("4 inferences", "5 inferences", 1),
                    text.replace("3 traces", "0 traces"), text.replace("25 bytes", "0 bytes", 1)):
            with self.assertRaises(ValueError):
                upgrade["replay"](bad)

    def test_withdrawal_needs_independent_recheck(self):
        def trial(block):
            return upgrade["withdrawal"](deliveries, decisions, tools, {block})["old"]

        delivery = dict(policy_sha256="rule", model_sha256="model", elf_sha256="elf", pack_sha256="pack")
        deliveries = {"old": delivery}
        tools = dict(previous="old", candidate="new")
        decisions = dict(previous=deliveries)
        self.assertEqual(trial("old"), [])
        decisions["candidate"] = {"old": dict(delivery, elf_sha256="other")}
        self.assertEqual(trial("old"), [])
        decisions["candidate"] = deliveries
        self.assertEqual(trial("old"), ["candidate"])
        for block in delivery.values():
            self.assertEqual(trial(block), [])
        tools["candidate"] = tools["previous"]
        self.assertEqual(trial("old"), [])

    def test_retained_rehearsal(self):
        path = Path(__file__).resolve().parents[1] / "experiments/release/upgrade-m76-m83.json"
        data = json.loads(path.read_bytes())
        self.assertEqual(data["schema"], "pel-upgrade-1")
        self.assertTrue(data["passed"] and data["complete"] and not data["host_only"])
        names = {"count", "distinct", "fill", "generic", "reads"}
        roles = set(upgrade["ROLES"])
        self.assertEqual(data["inputs"].keys(), names)
        self.assertEqual(data["projects"].keys(), roles | {"rollback"})
        self.assertEqual(data["receivers"].keys(), roles)
        self.assertNotEqual(data["deliveries"]["previous"]["pack_sha256"], data["deliveries"]["candidate"]["pack_sha256"])
        ids = {k: v["tools"]["pel-verify"] for k, v in data["releases"].items()}
        self.assertEqual(len(set(ids.values())), 2)
        for role in roles:
            self.assertEqual(data["receivers"][role], data["deliveries"])
            self.assertEqual(data["refused"][role], "machine model differs from policy")
            self.assertEqual(data["linux"][role]["cases"], 8)
            other, = roles - {role}
            self.assertEqual(data["linux"][role]["delivery"], other)
            self.assertEqual(data["linux"][role]["sha256"], data["deliveries"][other]["elf_sha256"])
            self.assertEqual(data["replay"][role]["traces"], 91)
            self.assertGreater(data["replay"][role]["inferences"], 5_000_000)
            self.assertEqual(data["projects"][role].keys(), names)
            for name, row in data["projects"][role].items():
                self.assertEqual(row["report"]["lock_sha256"], data["inputs"][name]["approved.lock"])
                self.assertEqual(row["after"]["changes"], 0)
                self.assertEqual(row["after"]["missing"], [])
                self.assertGreater(row["repeat"]["requests"], 0)
                self.assertEqual(row["repeat"]["hits"], row["repeat"]["requests"])
        for name in names:
            self.assertEqual(data["projects"]["previous"][name]["repeat"], data["projects"]["rollback"][name]["return"])
        self.assertEqual(data["changed_programs"], [])
        for role, key in (("verifier", ids["previous"]), ("model", data["deliveries"]["previous"]["model_sha256"]),
                          ("policy", data["deliveries"]["previous"]["policy_sha256"])):
            self.assertEqual(data["withdrawal"][role], upgrade["withdrawal"](data["deliveries"], data["receivers"], ids, {key}))
        for name, row in data["measurements"].items():
            self.assertEqual(row["status"] != 0, name.startswith("reject-"))
            self.assertTrue(all(row[k] > 0 for k in ("wall_s", "cpu_s", "peak_mib")))
        self.assertLess(data["scratch"]["retained_bytes"], data["scratch"]["distinct_bytes"])


class RetainedEvidence(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.audit = runpy.run_path(str(Path(__file__).with_name("upgrade_audit.py")))

    def test_rehearsal_links(self):
        folder = Path(__file__).resolve().parents[1] / "experiments/release"
        pairs = {p.stem[8:] for p in folder.glob("upgrade-*.json")}
        self.assertIn("m76-m83", pairs)
        self.assertEqual({p.stem[6:] for p in folder.glob("audit-*.json")}, pairs)
        for name in pairs:
            path = folder / f"upgrade-{name}.json"
            data = json.loads(path.read_bytes())
            result = json.loads((folder / f"audit-{name}.json").read_bytes())
            self.assertEqual(result["schema"], "pel-upgrade-audit-1")
            self.assertIs(result["consistent"], True)
            self.assertTrue(data["passed"] and data["complete"] and not data["host_only"])
            self.assertRegex(result["manifest_sha256"], r"^[0-9a-f]{64}$")
            self.assertEqual(result["result_sha256"], sha(path))
            self.assertEqual(result["measurements"], len(data["measurements"]))
            self.assertEqual(result["projects"], sorted(data["inputs"]))
            self.assertEqual(result["releases"], {k: v["manifest_sha256"] for k, v in data["releases"].items()})
            self.assertEqual(result["proposed_steps"], data.get("proposed_steps", {}))
            self.assertEqual(result.get("previous_steps", {}), data.get("previous_steps", {}))
            comparisons = upgrade["step_comparison"](data.get("previous_steps", {}), result["proposed_steps"])
            for name, item in comparisons.items():
                for role in ("previous", "candidate"):
                    proof = data["step_evidence"][role]["projects"][name]
                    self.assertEqual({k + ".proved.steps": v["bound"] for k, v in proof.items()},
                                     {k: v[role] for k, v in item["changes"].items()})
            self.assertEqual(result.get("changed_reasons", {}), data.get("changed_reasons", {}))
            self.assertIs(result["review_required"], bool(result["proposed_steps"] or data.get("changed_reasons")))
            self.assertIs(result["review_required"], data.get("review_required", False))
            self.assertEqual(result["replay"], data["replay"])
            self.assertEqual(result["changed_programs"], data["changed_programs"])

    def test_complete(self):
        result = self.root / "result.json"
        data = dict(schema="pel-upgrade-1", passed=True, complete=True, host_only=False,
                    kernel_sha256="a" * 64, driver_sha256="b" * 64)
        for key, value in (("passed", False), ("complete", False), ("host_only", True), ("kernel_sha256", "none")):
            result.write_text(json.dumps(data | {key: value}))
            with self.assertRaises(ValueError):
                self.audit["Audit"]({"result.json": result})
        reasons = dict(changed_reasons={"distinct": {}})
        for flag in ({}, dict(inspect_unbounded_reasons=False)):
            result.write_text(json.dumps(data | reasons | flag))
            with self.assertRaisesRegex(ValueError, "unbounded reason"):
                self.audit["Audit"]({"result.json": result})
        result.write_text(json.dumps(data | reasons | dict(inspect_unbounded_reasons=True)))
        self.audit["Audit"]({"result.json": result})

    def test_reason_text(self):
        case = UnboundedReasons()
        case.setUp()
        key = "main.proved.steps"
        before = case.form(case.stored, case.rows({}))
        after = case.form(case.stored, case.rows({key: case.new}))
        inputs = {"approved.lock": case.lock, "approved.text": hashlib.sha256(case.stored[1]).hexdigest()}
        inspect = self.audit["proposal"]
        result = inspect(before, after, inputs, False, True)
        self.assertEqual(result[2:4], (case.lock, {}))
        self.assertEqual(result[1]["changes"], 1)
        self.assertEqual(result[4][key]["candidate"], case.new)
        self.assertEqual(result[4][key]["previous_sha256"], case.digest(case.old))
        self.assertEqual(inspect(before, before, inputs, False, True)[4], {})
        other = case.form(case.stored, case.rows({"main.ensures": "changed"}))
        bounded = case.form(case.stored, case.rows({key: StepReview.bound(15)}))
        for args in ((before, after, inputs, False), (before, after, inputs, True), (before, other, inputs, False, True),
                     (before, bounded, inputs, True, True), (after, after, inputs, False, True),
                     (before, after, dict(inputs, **{"approved.text": "0" * 64}), False, True)):
            with self.subTest(args=args), self.assertRaises((ValueError, TypeError)):
                inspect(*args)

    def test_review_text(self):
        def reviewed(n):
            fact = StepReview.bound(n)
            key = "main.proved.steps"
            lock, text = StepReview.files([(key, fact)])
            sha = hashlib.sha256(lock).hexdigest()
            item = dict(key=key, text=fact, sha256=hashlib.sha256(fact.encode()).hexdigest(), change="same")
            record = dict(schema="pel-review-1", mode="main-and-trusted", previous_mode="main-and-trusted",
                          changes=0, previous_lock_sha256=sha, proposed_lock_sha256=sha, assumptions=[],
                          missing_facts=[], items=[item])
            return json.dumps(record), {"approved.lock": sha, "approved.text": hashlib.sha256(text).hexdigest()}
        old, original = reviewed(28)
        new, expected = reviewed(14)
        inspect = self.audit["proposal"]
        self.assertEqual(inspect(old, old, original, False)[3], {})
        result = inspect(old, new, original, True)[3]
        self.assertEqual(result["candidate"], expected)
        self.assertEqual(result["changes"]["main.proved.steps"], dict(previous=28, candidate=14))
        for args in ((old, new, original, False), (old, new, expected, True), (new, old, expected, True),
                     (old, new.replace("steps <= 14", "steps <= 13"), original, True)):
            with self.assertRaises(ValueError):
                inspect(*args)

    def test_no_new_search(self):
        trace = self.root / "measure.tsv"
        trace.write_text("run\tf\t0\t1\tshared\nrun\tg\t1\t2\tkept\n")
        self.assertEqual(upgrade["profile"](trace, True), dict(requests=2, hits=2))
        trace.write_text("run\tf\t0\t1\tproved\n")
        self.assertEqual(upgrade["profile"](trace, False), dict(requests=1, hits=0))
        for raw in (trace.read_text(), "run\tf\t0\t1\tfailed\n", "run\tf\tkept\n", ""):
            trace.write_text(raw)
            with self.assertRaises(ValueError):
                upgrade["profile"](trace, True)

    def test_matching_replays(self):
        name = "/tmp/trial/previous/projects/test/build/program.holproof"
        text = (f"file {name}: 3 steps, 1 lemmas, 0 theorems, 9 bytes, 0 sealed kept at most, 0.1 s, sha256 {'d' * 64}\n"
                f"names {name}: program_contract\nok: 1 files, 3 inference steps, 9 bytes\n"
                "axioms: eta, infinity, select\nguard: peak 1 MB, 0.1 s\n")
        logs = {}
        for impl in ("go", "py"):
            log = self.root / impl
            logs[f"previous/replay/{impl}0.log"] = log
            log.write_text(text)
        summary = dict(traces=1, inferences=3, bytes=9)
        replay = self.audit["replays"]
        found = replay(logs, "previous", summary)
        proof = self.audit["proof"]
        proof(found, "previous", "test", "program", "d" * 64, "program_contract")
        for field, value in (("test", "other"), ("program", "traces"), ("d" * 64, "0" * 64),
                             ("program_contract", "program_other")):
            with self.assertRaises(ValueError):
                proof(found, "previous", *[value if arg == field else arg for arg in
                                           ("test", "program", "d" * 64, "program_contract")])
        for invalid in (dict(summary, traces=2), dict(summary, inferences=4), dict(summary, bytes=8)):
            with self.assertRaises(ValueError):
                replay(logs, "previous", invalid)
        for source, change in (("program_contract", "fake"), ("d" * 64, "0" * 64), ("eta", "extra"),
                               ("3 inference", "4 inference"), ("guard: peak", "guard: stopped")):
            log.write_text(text.replace(source, change))
            with self.assertRaises(ValueError):
                replay(logs, "previous", summary)
        logs.pop("previous/replay/py0.log")
        with self.assertRaises(ValueError):
            replay(logs, "previous", summary)


if __name__ == "__main__":
    unittest.main()
