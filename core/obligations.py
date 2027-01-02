from contextlib import contextmanager, suppress
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def frame(words):
    if not words:
        return None
    inputs, arrays, wrapper, limit = map(int, words.split())
    return {
        "input_words": inputs,
        "local_array_words": arrays,
        "page_wrapper_words": wrapper,
        "proof_limit_words": limit,
    }


def units(tool, selected, inputs, system):
    cmd = [tool, "units", selected, "--system", system]
    result = subprocess.run(cmd, check=True, capture_output=True, text=True)
    found = {}
    for row in result.stdout.splitlines():
        name, kind, module, line, io, pre, post, releases, pages, calls, words, blockers = row.split("\t")
        if module not in inputs or name in found:
            raise ValueError("inconsistent function origins in selected program")
        found[name] = {
            "status": "open",
            "kind": kind,
            "origin": None if kind == "generated" else {"module": module, "line": int(line)},
            "with_io": io == "true",
            "conditions": {"requires": int(pre), "ensures": int(post), "releases": int(releases)},
            "pages": [int(n) for n in pages.split()],
            "frame": frame(words),
            "proof_blockers": blockers.split(),
            "calls": calls.split(),
            "callers": [],
        }
    for name in sorted(found):
        for callee in found[name]["calls"]:
            if callee not in found:
                raise ValueError("unresolved call in selected program")
            found[callee]["callers"].append(name)
    return found


class Build:
    def __init__(self, folder, tool, path, entry, system, out):
        from verify import ROOT, digest, sources

        self.tool = tool
        self.compiler = digest(tool.read_bytes())
        self.path = path
        self.entry = entry
        self.system = system
        self.local_name = out.parent == Path(".")
        self.files = sources(path, system)
        self.inputs = {}
        self.paths = []
        platform = ROOT / "core/system" / f"{system}.pel"
        for file, data in [(path, self.files.source), *self.files.modules]:
            module = "." if not self.paths else "system" if file == platform else file.stem
            if module in self.inputs or any(line.startswith(b"//= ") for line in data.splitlines()):
                raise ValueError("ambiguous source origins, use distinct modules without compiler line markers")
            self.inputs[module] = identity(data)
            copy = folder / f"input-{len(self.paths)}.pel"
            copy.write_bytes(data)
            self.paths.append(copy)

    def record(self, selected, body, rooms, checks):
        self.body = body
        self.selection = identity(selected.read_bytes())
        self.functions = units(self.tool, selected, self.inputs, self.system)
        if self.entry not in self.functions:
            raise ValueError("missing entry in selected program")
        self.rooms = {name: size for name, size, *_ in rooms}
        self.checks = checks or "none"

    def report(self, program):
        from verify import digest, sources

        image = program.read_bytes()
        at = image.find(self.body)
        if not self.body or at < 0:
            raise ValueError("the executable does not contain the compiler payload")
        if image.find(self.body, at + 1) >= 0:
            at = None
        if self.files != sources(self.path, self.system) or self.compiler != digest(self.tool.read_bytes()):
            raise ValueError("build inputs changed while preparing the report, build again")
        return {
            "format": "pel-build-obligations-v1",
            "status": "open",
            "entry": self.entry,
            "target": {"architecture": "aarch64", "system": self.system},
            "runtime_checks": self.checks,
            "room_bytes": self.rooms,
            "compiler_sha256": self.compiler,
            "inputs": self.inputs,
            "selection": self.selection,
            "payload": identity(self.body) | {"offset": at},
            "executable": identity(image),
            "open": {
                "per_function": ["behavior", "memory_and_effects", "call_contracts", "translation"],
                "program": ["entry_and_exit", "linkage", "whole_program_behavior"],
            },
            "functions": self.functions,
        }


def destination(path):
    if path.exists() or path.is_symlink():
        raise ValueError(f"{path} exists, use fresh paths for the executable and report")
    try:
        return path.parent.resolve(strict=True) / path.name
    except RuntimeError as e:
        raise ValueError(f"cannot resolve {path}") from e


@contextmanager
def stage(tool, path, entry, system, out, report):
    output, target = destination(out), destination(report)
    if output == target:
        raise ValueError("choose different paths for --out and --obligations")
    with (
        tempfile.TemporaryDirectory() as sources_dir,
        tempfile.TemporaryDirectory(dir=output.parent) as binary_dir,
    ):
        build = Build(Path(sources_dir), tool, path, entry, system, out)
        modules = {name.casefold() + ".pel" for name in build.inputs if name not in (".", "system")}
        for chosen in (output, target):
            if chosen.name.casefold() in modules and chosen.parent.samefile(path.parent):
                raise ValueError(f"{chosen} would shadow an imported module")
        binary = Path(binary_dir) / output.name
        yield build, binary
        data = build.report(binary)
        publish(output, target, binary, data)


def publish(output, target, binary, data):
    publish_bytes(output, target, binary, (json.dumps(data, indent=2, sort_keys=True) + "\n").encode())


def publish_bytes(output, target, binary, data):
    with tempfile.TemporaryDirectory(dir=target.parent) as report_dir:
        pending = Path(report_dir) / "report"
        pending.write_bytes(data)
        pending.chmod(0o600)
        os.link(binary, output)
        try:
            os.link(pending, target)
        except BaseException:
            with suppress(FileNotFoundError):
                if os.path.samestat(output.lstat(), binary.stat()):
                    output.unlink()
            raise
