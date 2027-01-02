import runpy
import unittest
from pathlib import Path

linear_review = runpy.run_path(str(Path(__file__).with_name("checked.py")))["linear_review"]
BASE, FIRST, HEAD, OTHER, TREE = (c * 40 for c in "abcde")


def revision(sha, *parents, tree=TREE):
    return {"sha": sha, "parents": [{"sha": p} for p in parents], "commit": {"tree": {"sha": tree}}}


class ReviewHistory(unittest.TestCase):
    def test_single_commit_and_follow_up(self):
        self.assertTrue(linear_review([revision(HEAD, BASE)], BASE, HEAD, TREE))
        revisions = [revision(FIRST, BASE, tree=OTHER), revision(HEAD, FIRST)]
        self.assertTrue(linear_review(revisions, BASE, HEAD, TREE))

    def test_history_must_connect_the_reviewed_base_to_the_exact_head(self):
        a = revision(FIRST, BASE)
        b = revision(HEAD, FIRST)
        for history in ([], [a], [b], [b, a], [a, a, b], [a, revision(HEAD, BASE)],
                        [revision(FIRST, OTHER), b], [a, revision(HEAD, FIRST, OTHER)],
                        [a, revision(HEAD, FIRST, tree=OTHER)], [a, b, revision(OTHER, HEAD)],
                        [revision("short", BASE), revision(HEAD, "short")],
                        [a, revision(BASE, FIRST), revision(HEAD, BASE)]):
            with self.subTest(history=history):
                self.assertFalse(linear_review(history, BASE, HEAD, TREE))


if __name__ == "__main__":
    unittest.main()
