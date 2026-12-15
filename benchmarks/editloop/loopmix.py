import importlib.util
from pathlib import Path


def configure():
    here = Path(__file__).resolve()
    spec = importlib.util.spec_from_file_location("pel_edit_mixed", here.with_name("mixed.py"))
    suite = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(suite)
    suite.SCHEMA = "pel-edit-loop-reuse-1"
    suite.SETTINGS["PEL_EDIT_LOOPS"] = "1"
    original = suite.drivers
    suite.drivers = lambda: original() | {"loopmix": suite.src["sha"](here)}
    return suite


suite = configure()
validate = suite.validate


if __name__ == "__main__":
    suite.main()
