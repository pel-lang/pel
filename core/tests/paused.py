import json
from pathlib import Path
import unittest

LIST = Path(__file__).with_name("paused.json")
KEPT = ("test_terms", "test_json_", "test_set_get")


def paused():
    found = json.loads(LIST.read_text())
    for name, reason in found.items():
        if not reason or name.split(".")[-1].startswith(KEPT):
            raise ValueError(f"{name} cannot be paused")
    return found


def checked(tests):
    found = paused()
    known = {f"{suite}.{name}" for suite, name in tests}
    for name in found:
        if name.split("/")[0] not in known:
            raise ValueError(f"no test {name}")
    return found


def skip_paused(suite, case):
    reason = paused().get(f"{suite}.{case._testMethodName}")
    if reason and not case.resume:
        raise unittest.SkipTest("paused: " + reason)
