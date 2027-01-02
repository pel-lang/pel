from pathlib import Path
from struct import pack
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import application
from author.lineage import Lineage
from linked_names import FORMATS


ROOT = "pel_local.main"
RET = 0xD65F03C0
CALL = 0x94000000


def generation(fmt, calls, bodies, *, names=(), inline=(), entries=()):
    _, build, prefix = fmt
    listing = [f"body\t{key}" for key in calls]
    for key, children in calls.items():
        listing.extend(f"call\t{key}\t{child}" for child in children)
    for key, name in names:
        listing.append(f"local\t{key}\t{name}\t{application.local_label(key, name)}")
    listing.extend(f"inline\t{key}" for key in inline)
    listing.extend(f"entry\t{key}\tpel_body_{key}" for key in entries)
    units = application.inventory("\n".join(listing))
    state = application.Generation(None, None, {}, 0, 0, None, units)
    state.executable = build([(prefix + name, pack(f"<{len(words)}I", *words)) for name, words in bodies])
    return state


class Selection(unittest.TestCase):
    def test_only_reachable_nearest_callers(self):
        target = "pel_local.local4_math_tag.8"
        generic = "pel_local.visit.Row.8.fn.fold"
        calls = {
            ROOT: ["bridge", generic, "other"],
            "bridge": ["pel_local.group"],
            "pel_local.group": ["pel_local.expand", target],
            "pel_local.expand": [target, target],
            generic: ["pel_local.expand"],
            "other": [],
            "unused": [target],
            target: [],
        }
        names = [(target, "math.tag[u8]")]
        bodies = [(n, [RET]) for n in ("bridge", generic, "other", "unused", "pel_local_group")]
        for fmt in FORMATS:
            with self.subTest(system=fmt[0]):
                state = generation(fmt, calls, bodies, names=names, inline=[target])
                choice = Lineage(state)
                self.assertEqual(choice.containers("math.tag[u8]"), (generic, "pel_local_group"))
                for unknown in ("tag", "math.tag", "math.tag[u16]", target, "other"):
                    self.assertEqual(choice.containers(unknown), ())
                state = generation(fmt, calls, bodies, names=names)
                self.assertEqual(Lineage(state).containers("math.tag[u8]"), ())

    def test_explicit_entry_and_unlabelled_scalar_instance(self):
        target = "pel_local.flag"
        instance = "pel_local.bucket.i16.32"
        calls = {ROOT: ["select", instance], "select": [target], instance: [target], target: []}
        args = dict(names=[(target, "bits.flag")], inline=[target], entries=["select"])
        bodies = [(name, [RET]) for name in ("select", "pel_body_select", "pel_instance_6_bucket_i16_32")]
        for fmt in FORMATS:
            with self.subTest(system=fmt[0]):
                state = generation(fmt, calls, bodies, **args)
                self.assertEqual(Lineage(state).containers("bits.flag"),
                                 ("pel_body_select", "pel_instance_6_bucket_i16_32"))
                state = generation(fmt, calls, bodies[:1], **args)
                self.assertEqual(Lineage(state).containers("bits.flag"), ())

    def test_ambiguity_and_recursion_do_not_widen_the_search(self):
        target = "pel_local.total"
        calls = {ROOT: ["outer"], "outer": ["inner"], "inner": [target], target: []}
        args = dict(names=[(target, "stats.total")], inline=[target])
        bodies = [("outer", [RET]), ("inner", [RET])]
        for fmt in FORMATS:
            with self.subTest(system=fmt[0]):
                for extra in [("inner", [RET]), ("pel_local_total", [RET])]:
                    state = generation(fmt, calls, [*bodies, extra], **args)
                    self.assertEqual(Lineage(state).containers("stats.total"), ())
                cycle = {**calls, target: ["inner"]}
                state = generation(fmt, cycle, bodies, **args)
                self.assertEqual(Lineage(state).containers("stats.total"), ())
                state = generation(fmt, calls, bodies, **args)
                state.executable = b""
                self.assertEqual(Lineage(state).containers("stats.total"), ())

    def test_helper_requires_one_surviving_direct_call(self):
        local = "pel_local.local3_bit_measure"
        calls = {ROOT: ["fit", "lost"], "fit": [local, "lost"], local: [], "lost": []}
        names = [(local, "bit.measure")]
        for fmt in FORMATS:
            with self.subTest(system=fmt[0]):
                def choose(words, edges=calls, **options):
                    bodies = [("fit", words), ("pel_local_local3_bit_measure", [RET]), ("lost", [RET])]
                    state = generation(fmt, edges, bodies, names=names, **options)
                    return Lineage(state).helper("fit")

                self.assertEqual(choose([CALL + 2, RET]), "bit.measure")
                self.assertEqual(choose([CALL + 3, RET]), "lost")
                self.assertIsNone(choose([CALL + 2, RET], inline=[local]))
                self.assertIsNone(choose([CALL + 2, RET], entries=["fit"]))
                self.assertIsNone(choose([CALL + 2, RET], {**calls, ROOT: ["lost"]}))
                self.assertIsNone(choose([CALL + 2, RET], {**calls, local: ["fit"]}))
                self.assertIsNone(choose([CALL + 3, RET], {**calls, "fit": [local]}))
                self.assertIsNone(choose([CALL + 3, CALL + 3, RET]))
                self.assertIsNone(choose([CALL + 3, CALL + 2, RET]))
                self.assertIsNone(choose([0x14000002, RET]))

    def test_local_caller_can_call_a_public_helper_before_it(self):
        caller = "pel_local.limit"
        calls = {ROOT: [caller], caller: ["maximum"], "maximum": []}
        bodies = [("maximum", [RET]), ("pel_local_limit", [0x97FFFFFF, RET])]
        for fmt in FORMATS:
            with self.subTest(system=fmt[0]):
                state = generation(fmt, calls, bodies, names=[(caller, "sizes.limit")])
                self.assertEqual(Lineage(state).helper("sizes.limit"), "maximum")
                self.assertIsNone(Lineage(state).helper("limit"))


if __name__ == "__main__":
    unittest.main()
