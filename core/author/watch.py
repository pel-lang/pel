from dataclasses import dataclass
from pathlib import Path
import sys
from types import MappingProxyType

from verify import HERE, MODEL, ROOT, Rejected, stamp, theory_paths


@dataclass(frozen=True)
class Snapshot:
    tools: tuple
    theories: MappingProxyType

    def read(self, path):
        if path not in self.theories:
            raise Rejected(f"{path} is outside the watched model")
        return self.theories[path]


class Dependencies:
    def __init__(self, binaries, checker):
        tools = [binaries / tool for tool in ("pel-core", "pel-prover", "pel-receive")]
        tools.append(HERE / "verify.py")
        if checker:
            tools.extend([Path(sys.executable), checker, HERE / "check/replay.py", HERE / "check/linked.py"])
        self.pins = {path: stamp(path) for path in tools}
        self.compiler = self.pins[binaries / "pel-core"]
        model = theory_paths(ROOT / "prover/theories", MODEL)
        self.theories = [
            *(path for _, paths in model for path in paths),
            HERE / "proof/deliver.thy", HERE / "proof/deliver_layout.thy",
            HERE / "proof/calm/runs.thy", HERE / "proof/calm/front.thy",
        ]

    def revision(self):
        try:
            tools = tuple(
                (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
                for s in (path.stat() for path in self.pins)
            )
            return Snapshot(tools, MappingProxyType({path: path.read_bytes() for path in self.theories}))
        except OSError as error:
            return str(error)

    def confirm(self, revision):
        if isinstance(revision, str):
            raise Rejected(revision)
        for path, expected in self.pins.items():
            if stamp(path) != expected:
                raise Rejected(f"{path.name} changed during the check, restore it or restart the command")
        return revision.read

    def confirm_compiler(self, copy):
        if stamp(copy) != self.compiler:
            raise Rejected("the compiler changed while the watch was starting")
