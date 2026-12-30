from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from author.projection import Projection
from definitions import inventory, program_bodies, projection
from verify import OUTPUT, ROOT, Rejected, Session, Sources


ROOT_TEXT = b"""use helper;
pub fn run(x: usize) -> usize { return twice(x) + one(x); }
"""
HELPER = b"""fn one(x: usize) -> usize { return x + 1; }
fn twice(x: usize) -> usize { return one(one(x)); }
"""


def files(helper=HELPER, src=ROOT_TEXT, name="helper"):
    return Sources(src, ((Path(name + ".pel"), helper),))


class ProjectedEntries(unittest.TestCase):
    def test_edited_inventory_errors_and_body_deltas(self):
        with Session(ROOT / "target/release", ROOT / "prover/theories", revisions=True) as session:
            service = Projection(session, "run")

            def compare(current, names=("one", "twice", "missing")):
                content = service.inventory(session, "run", current)
                chosen = projection(session, "run", current)
                rows, = session.compiler.render(("members.tsv",), "entries", chosen, OUTPUT)
                self.assertEqual(content, rows)
                actual = service.bodies(session, "run", current, names)
                self.assertEqual(actual, program_bodies(session, "run", current, names))
                return actual

            initial = compare(files())
            self.assertEqual(initial[-1][:1], b"\1")
            unchanged = compare(files())
            self.assertIs(unchanged[0], initial[0])
            for n in (b"2", b"3", b"45678"):
                current = files(HELPER.replace(b"+ 1", b"+ " + n))
                self.assertIsNone(service.bodies(session, "run", current, ("one",)))
                changed = compare(current)
                self.assertNotEqual(changed[0], initial[0])
                self.assertNotEqual(changed[1], initial[1])
            compare(files(), ("twice", "one"))
            moved = files(b"\n\n" + HELPER, ROOT_TEXT.replace(b"helper", b"other"), "other")
            compare(moved)
            found = inventory(session, "run", moved, service=service)
            self.assertEqual((found["one"]["module"], found["one"]["line"]), ("other", 3))
            branch = files(src=ROOT_TEXT.replace(b"twice(x) + ", b""))
            self.assertEqual(compare(branch)[1][:1], b"\1")
            unresolved = files(src=ROOT_TEXT.replace(b"twice", b"absent"))
            self.assertEqual(compare(unresolved)[1][:1], b"\1")
            for bad in (
                files(HELPER.replace(b"+ 1", b"+ ")),
                files(src=ROOT_TEXT.replace(b"pub fn", b"fn")),
                files(src=ROOT_TEXT.replace(b"twice(x)", b"twice(")),
                Sources(ROOT_TEXT, ()),
                Sources(ROOT_TEXT, files().modules + ((Path("extra.pel"), b""),)),
            ):
                with self.assertRaises(Rejected, msg=bad) as slow:
                    inventory(session, "run", bad)
                with self.assertRaises(Rejected, msg=bad) as fast:
                    inventory(session, "run", bad, service=service)
                self.assertEqual(str(fast.exception), str(slow.exception))
                self.assertIsNone(service.bodies(session, "run", files(), ("one",)))
                self.assertEqual(compare(files()), initial)
            service.worker.process.kill()
            service.worker.process.wait()
            names = ("one", "twice")
            bodies = program_bodies(session, "run", files(), names, service=service)
            self.assertEqual(bodies, initial[:2])
            self.assertTrue(service.worker.stopped)


if __name__ == "__main__":
    unittest.main()
