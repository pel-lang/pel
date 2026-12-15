from pathlib import Path
import runpy


HERE = Path(__file__).resolve()
suite = runpy.run_path(str(HERE.with_name("loopmix.py")))["suite"]
suite.SCHEMA = "pel-edit-code-lookup-1"
suite.SETTINGS["PEL_EDIT_CODEMAP"] = "1"
original = suite.drivers
suite.drivers = lambda: original() | {"lookup": suite.src["sha"](HERE)}
validate = suite.validate


if __name__ == "__main__":
    suite.main()
