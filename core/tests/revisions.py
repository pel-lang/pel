from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import component
import contract
import verify


CORE = verify.ROOT / "target/release/pel-core"
OUT = verify.OUTPUT
SOURCE = b"pub fn value(n: usize) -> usize { return n ^ 31; }"
PAGE = b"fn value(n: usize) -> usize stack 0 ensures result == (n ^ 31);"
CLAIM = (*verify.CONTRACT, *verify.SCRIPTS, "reasons.txt", "found.tsv", "origins.tsv", "search.txt")


class Revisions(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.cold = verify.InstalledCompiler(CORE, Path(folder.name))
        self.live = verify.Compiler(CORE, Path(folder.name), budget=0, revisions=True)
        self.requests = self.live.requests
        self.addCleanup(self.requests.close)

    def same(self, files, *args):
        expected = self.cold.render(files, *args)
        self.assertEqual(self.live.render(files, *args), expected)
        return expected

    def refused(self, *args):
        with self.assertRaises(verify.Rejected) as expected:
            self.cold.render((), *args)
        with self.assertRaises(verify.Rejected) as found:
            self.live.render((), *args)
        self.assertEqual(str(found.exception), str(expected.exception))

    def test_selection_policy_and_proof_files_follow_the_edit(self):
        proposals = []
        for value in (b"31", b"87", b"31"):
            code = SOURCE.replace(b"31", value)
            page = PAGE.replace(b"31", value)
            chosen, = self.same(("chosen.pel",), "select", code, "value", OUT)
            worker = self.requests.worker
            self.refused("select", code, "missing", OUT)
            self.same(("policy.thy",), "window-page", page, OUT)
            self.refused("page", page.replace(b"usize", b"wrong"), OUT)
            self.same(("policy.thy", "client.thy"), "page", page, OUT, chosen)
            self.assertIs(worker, self.requests.worker)
            image, = self.cold.render(("body.bin",), "compile", chosen, OUT)
            proposals.append(self.same(CLAIM, "prove", image, chosen, OUT))
            self.assertIsNot(worker, self.requests.worker)
            worker = self.requests.worker
            self.refused("prove", image[:-1], chosen, OUT)
            self.assertIsNot(worker, self.requests.worker)
        self.assertNotEqual(proposals[0], proposals[1])
        self.assertEqual(proposals[0], proposals[2])
        self.assertEqual(self.live.hits, 0)

    def test_reader_holds_the_checked_row_for_this_declaration(self):
        for text in (PAGE, PAGE.replace(b"0 ensures", b"16 ensures"), PAGE):
            expected = component.declared(text)
            row = expected.row
            with mock.patch.object(contract, "ask", side_effect=AssertionError):
                page = component.declared(text, reader=self.live.read_contract)
                self.assertEqual(page.stack, expected.stack)
                self.assertEqual(page.row, row)
        text = "use limits;\npub fn value(n: usize) -> usize requires n < LIMIT { return n; }"
        pages = []
        for limit in (5, 9):
            used = (f"const LIMIT: usize = {limit};",)
            args = ("told", text, "value")
            expected = contract.ask(*args, used=used)
            pages.append(self.live.read_contract(*args, used=used))
            self.assertEqual(pages[-1], expected)
        self.assertNotEqual(*pages)
        with self.assertRaises(contract.Unsaid) as missing:
            contract.ask("told", text, "missing", used=used)
        with self.assertRaises(contract.Unsaid) as found:
            self.live.read_contract("told", text, "missing", used=used)
        self.assertEqual(str(found.exception), str(missing.exception))
        self.assertEqual(self.live.calls, 0)

    def test_worker_restarts_after_settings_change_or_interruption(self):
        self.live.env = verify.child(CORE.parent)
        self.same(("chosen.pel",), "select", SOURCE, "value", OUT)
        first = self.requests.worker
        env = self.live.env
        env["PEL_DISPATCH"] = "0" if env.get("PEL_DISPATCH") == "1" else "1"
        self.same(("chosen.pel",), "project", SOURCE, "value", OUT)
        second = self.requests.worker
        self.assertIsNot(second, first)
        self.assertEqual(second.settings["PEL_DISPATCH"], env["PEL_DISPATCH"])
        second.process.kill()
        second.process.wait(timeout=5)
        with self.assertRaises(verify.Rejected):
            self.live.render(("chosen.pel",), "select", SOURCE, "value", OUT)
        self.assertIsNone(self.requests.worker)
        self.same(("chosen.pel",), "select", SOURCE, "value", OUT)

    def test_progress_and_open_conditions_keep_the_command_behavior(self):
        self.live.early = mock.Mock()
        self.same(("chosen.pel",), "select", SOURCE, "value", OUT)
        self.assertIsNone(self.requests.worker)
        self.live.early = None
        for compiler in (self.cold, self.live):
            with self.assertRaises(verify.OpenCondition) as found:
                compiler.render((), "--report-open", "compile", b"invalid", OUT)
            self.assertIn("expected 'fn'", str(found.exception))
        self.same(("chosen.pel",), "select", SOURCE, "value", OUT)
        self.requests.close()
        self.assertIsNone(self.requests.worker)

    def test_parallel_calls_keep_their_own_replies(self):
        sources = [PAGE.replace(b"31", str(i).encode()).decode() for i in range(8)]
        with ThreadPoolExecutor(3) as pool:
            replies = pool.map(lambda s: self.live.read_contract("told", s, "value"), sources)
            self.assertEqual(list(replies), [contract.ask("told", s, "value") for s in sources])


if __name__ == "__main__":
    unittest.main()
