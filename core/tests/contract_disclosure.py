from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from contract import functions
from verify import HERE as CORE, SYSTEM

CALLS = (CORE / "system" / f"{SYSTEM}.pel").read_text()


class ContractDisclosure(unittest.TestCase):
    def claim(self, ensures):
        source = f"""use system;

pub fn status(args: &[u8]) -> usize with io
    ensures {ensures}
{{
    return 0;
}}
"""
        return functions(source, CALLS)["status"].told()

    def test_status_without_writable_buffers(self):
        for clause, warned in (
            ("result <= 255", False),
            ("result < 0x100", False),
            ("result == 256", True),
            ("result <= 0x100", True),
            ("result == 0 || result == 256", True),
            ("!(args.len() > 0 && result <= 1 && args.len() < 5)", True),
            ("args.len() > 0 ==> io.sent == old(io.sent) && result <= 7", True),
            ("io.sent == old(io.sent) && result < 256", False),
            ("result<=2_55", False),
            ('result < 257, args.matches_at(0, b"&&result==1&&")', True),
        ):
            with self.subTest(clause=clause):
                self.assertEqual("256 is 0 too" in self.claim(clause), warned)

    def test_result_and_history_are_independent(self):
        for clause, result, history in (
            ("result <= 1", True, False),
            ("io.sent == old(io.sent)", False, True),
            ("result <= 1, io.sent == old(io.sent)", True, True),
            ('args.matches_at(0, b"result io")', False, False),
            ("forall i in 0..result: args[i] == 42", True, False),
        ):
            with self.subTest(clause=clause):
                text = self.claim(clause)
                self.assertEqual("the result: it may be any value" in text, not result)
                self.assertEqual("what it prints or writes to files" in text, not history)

    def test_two_return_words_are_not_an_exit_status(self):
        cases = functions((CORE / "tests/two_results.pel").read_text(), CALLS)
        for name in ("take_named", "take_framed"):
            with self.subTest(name=name):
                text = cases[name].told()
                self.assertNotIn("256 is 0 too", text)
                self.assertIn("what it prints or writes to files", text)

    def test_private_contract_is_outside_the_public_claim(self):
        source = """fn step(x: usize) -> usize
    ensures result == x
{
    return x;
}

pub fn keep(x: usize) -> usize
    ensures result == x
{
    return step(x);
}
"""
        changed = source.replace("result == x", "result != x", 1)
        report = functions(source)["keep"].told()
        self.assertEqual(report, functions(changed)["keep"].told())
        self.assertIn("result == x", report)
        self.assertIn("the contracts of helpers (step), which are outside the claim for keep", report)

    def test_borrowed_fields_are_distinct(self):
        source = """struct State { used: &mut [u8], spare: &mut [u8] }

pub fn set(state: State) -> usize
    requires state.used.len() > 0
    ensures state.used[0] == 7, result == 0
{
    state.used[0] = 7;
    return 0;
}
"""
        self.assertEqual(functions(source)["set"].silent(), ["what state.spare holds afterwards"])


if __name__ == "__main__":
    unittest.main()
