from copy import deepcopy
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
fixtures = runpy.run_path(str(ROOT / "hol/edit_fixture.py"))
digest = fixtures["digest"]


def settings(search):
    source = search["source"]()
    snap = search["base"]["snap"]
    raw = source["main.pel"]
    edit = raw.replace(b"put(out, 0, 0);", b"put(out, 0, 7);")
    bad = raw.replace(b"return i;", b"return 0;")
    runs = {}
    for name, options in search["schedule"]():
        alias = name in ("explicit", "restore")
        key = "default" if alias else name
        variants = dict(initial=raw, repeat=raw)
        bodies = ["shared" if alias else "proved"]
        if name == "default":
            variants.update(operand=edit, invalid=bad, repair=edit, repeated_repair=edit, original=raw)
            bodies = ["proved", "proved", "failed", "shared", "shared"]
        rows = {}
        for i, (label, content) in enumerate(variants.items(), 1):
            inputs = snap["identity"](snap["root"](source | {"main.pel": content}))
            row = rows[label] = dict(id=i, target="main", applied=True, inputs=inputs)
            if label == "invalid":
                row.update(stages=["rejected"], rejected="could not prove that main meets its contract")
                continue
            row.update(stages=["generated", "checked"],
                       report=dict(OK=True, Name="main", Files=7, Steps=120, Axioms=["eta"], Contract="pel_main_spec",
                                   Code=digest(inputs), Proof=digest(key, inputs), Calls=["put"], LocalStack=16))
            if label.startswith("repeat"):
                row.update(stages=["checked"], reused_from=i - 1)
        runs[name] = dict(rows=rows, options=options, bodies=bodies, session=dict(status=0),
                          key=digest("key", key), own=digest("own", key))
    runs["default"]["independent"] = dict(files=7, replay=fixtures["REPLAY"])
    return dict(schema=search["SCHEMA"], passed=True, jobs=4, tools=fixtures["tools"](), runs=runs)


class EditDefaults(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.search = runpy.run_path(str(ROOT / "benchmarks/editloop/search.py"))
        cls.suite = runpy.run_path(str(ROOT / "benchmarks/editloop/defaults.py"))["suite"]
        cls.options = settings(cls.search)
        cls.paired = fixtures["paired"](vars(cls.suite))
        cls.reverse = fixtures["reverse"](cls.paired, cls.suite)

    def test_editor_settings_and_reuse(self):
        self.search["validate"](self.options, replay=True)
        for data, old, new in ((self.paired, "before", "after"), (self.reverse, "after", "before")):
            self.suite.validate(data, retained=True)
            self.assertEqual(data["settings"], {})
            self.assertEqual(data["tools"][new], self.options["tools"])
            self.assertEqual(data["tools"][old], self.paired["tools"]["before"])
            self.assertEqual(data["tools"][old]["pel-check"], data["tools"][new]["pel-check"])
            total = data["summary"]["total"]
            for side in (old, new):
                edits = total["edit"][side]
                self.assertEqual(edits["confirmed_s"]["n"], 49)
                self.assertEqual(total["repeat"][side]["within_ms"]["20"], 49)
                self.assertEqual(edits["proof"]["hits"], 98)
                self.assertEqual(edits["checker"]["ObligationHits"], 49)
                self.assertGreater(edits["checker"]["Replayed"], 0)

    def test_option_identity_and_replay(self):
        result = deepcopy(self.options)
        runs = result["runs"]
        default = runs["default"]
        rows = default["rows"]
        for target, key, value in (
            (default["independent"], "replay", default["independent"]["replay"].replace("unchecked: 0", "unchecked: 1")),
            (rows["invalid"], "inputs", rows["operand"]["inputs"]),
            (rows["invalid"], "rejected", "broken command"),
            (rows["repair"]["report"], "Code", rows["original"]["report"]["Code"]),
            (rows["repeated_repair"], "reused_from", rows["invalid"]["id"]),
            (runs["explicit"], "bodies", ["proved"]),
            (runs["restore"], "own", runs["off"]["own"]),
            (runs["off"], "key", default["key"]),
        ):
            with self.subTest(key=key), patch.dict(target, {key: value}), self.assertRaises(ValueError):
                self.search["validate"](result, replay=True)
        for name in self.search["OPTIONS"]:
            for field, value in (("key", default["key"]), ("own", default["own"]), ("bodies", ["shared"])):
                with self.subTest(name=name, field=field), patch.dict(runs[name], {field: value}), self.assertRaises(ValueError):
                    self.search["validate"](result, replay=True)

    def test_no_hidden_flags_or_different_inputs(self):
        data = deepcopy(self.paired)
        row = data["cases"]["checker"]["rows"]["args/edit-loop-guard"]
        for target, key, value in (
            (data["drivers"], "defaults", "d" * 64),
            (data["settings"], "PEL_FAST", "1"),
            (row, "snapshot", "d" * 64),
            (data["summary"]["total"]["edit"]["after"]["confirmed_s"], "p95", 0.01),
        ):
            with patch.dict(target, {key: value}), patch.dict(data, {"binding": self.suite.binding(data)}):
                with self.assertRaises(ValueError):
                    self.suite.validate(data, retained=True)


if __name__ == "__main__":
    unittest.main()
