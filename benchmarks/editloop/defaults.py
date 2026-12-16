import os
import time
from pathlib import Path
import runpy


HERE = Path(__file__).resolve()
suite = runpy.run_path(str(HERE.with_name("lookup.py")))["suite"]
suite.SCHEMA = "pel-edit-defaults-1"
suite.SETTINGS = {}
original = suite.drivers
suite.drivers = lambda: original() | {"defaults": suite.src["sha"](HERE)}


class Editor(suite.structural["Editor"]):
    def __init__(self, stack, folder, tools, files, jobs, side, cache):
        self.files = files
        self.path = folder / "project"
        self.path.mkdir(parents=True)
        for key, data in files.items():
            (self.path / key).write_bytes(data)
        self.profile = folder / "timing.tsv"
        self.log = folder / "request.tsv"
        env = {k: v for k, v in os.environ.items() if not k.startswith("PEL_")}
        env.update(PEL_CACHE=str(cache), PEL_JOBS=str(jobs), PEL_EDIT_PROFILE=str(self.profile))
        cmd = (tools / "pel", "edit", self.path, "--snapshot")
        session = suite.caller["session"]["Session"]
        self.session = stack.enter_context(session(cmd, env, folder / "editor.log"))
        self.tree = self.prior = None
        self.pos = 0

    def step(self, target, label, changes, number):
        if label != "invalid":
            return super().step(target, label, changes, number)
        snap = suite.snap
        spent = 0

        def prepare():
            nonlocal spent
            start = time.thread_time()
            self.tree, request = snap["request"](self.tree, target, changes)
            spent += time.thread_time() - start
            return request

        def confirm(events):
            nonlocal spent
            start = time.thread_time()
            suite.require(list(events) == ["rejected"], "missing rejection or unexpected proof")
            report = events["rejected"]
            suite.require(report["snapshot"] == snap["SCHEMA"] and report["applied"] is True
                          and report["inputs"] == snap["identity"](self.tree) and report["linked"] is False
                          and report["id"] == number and report["name"] == target, "unbound rejection")
            diagnostic = report["error"]
            suite.require(f"could not prove that {target} meets its contract" in diagnostic
                          and f"the ensures of {target} at this return" in diagnostic
                          and "the requires of finish at this call" in diagnostic, "different rejection reason")
            spent += time.thread_time() - start

        events, metrics = self.session.request(target, prepare=prepare, confirm=confirm)
        metrics["client_cpu_s"] = round(spent, 6)
        with self.profile.open("rb") as stream:
            stream.seek(self.pos)
            self.log.write_bytes(stream.read())
            self.pos = stream.tell()
        suite.require(not (self.path / "build").exists(), "invalid edit changed the project")
        profile = suite.caller["session"]["base"]["profile"](self.log, target)
        self.prior = None
        return suite.pairs["readout"](dict(inputs=events["rejected"]["inputs"], stages=list(events),
                                           process=metrics, profile=profile))


suite.structural["Editor"] = Editor
validate = suite.validate


if __name__ == "__main__":
    suite.main()
